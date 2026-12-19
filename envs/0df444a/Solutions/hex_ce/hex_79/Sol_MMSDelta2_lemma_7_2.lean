-- Prove2me | solution 1 for MMSDelta2.lemma_7_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:54:44.094222+00:00
-- url     : https://prove2.me/submissions/26eb66d1-a55e-4355-a549-68e49eab4d52

import Mathlib
import Definitions.hex_81.hex_c7.Def_MMSDelta2_Parameters

open MMSDelta2 MMSDelta2.FourPartInstance Finset

private def digits {n : ℕ} (D : ℕ) (f : Fin n → ℕ) (a : ℕ) :=
  ∑ i, f i * D ^ i.val + D ^ n * a

private lemma split_digits {n : ℕ} (D : ℕ) (f : Fin (n+1) → ℕ) (a : ℕ) :
    digits D f a = f 0 + D * digits D (fun i : Fin n => f i.succ) a := by
  unfold digits
  rw [Fin.sum_univ_succ, mul_add, mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ',
    mul_left_comm D (f _), mul_assoc, add_assoc]

-- The carry after the block of n digits is unrestricted.
private lemma read_digits {n D : ℕ} {f g : Fin n → ℕ} {a b : ℕ}
    (hf : ∀ i, f i < D) (hg : ∀ i, g i < D) (h : digits D f a = digits D g b) :
    f = g ∧ a = b := by
  induction n with
  | zero => exact ⟨Subsingleton.elim _ _, by simpa [digits] using h⟩
  | succ n ih =>
    rw [split_digits, split_digits D g] at h
    have he := congrArg (· % D) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] at he
    rw [he] at h
    have htail := Nat.mul_left_cancel (Nat.zero_le _ |>.trans_lt (hf 0)) (Nat.add_left_cancel h)
    obtain ⟨hfg, hab⟩ := ih (fun i => hf i.succ) (fun i => hg i.succ) htail
    refine ⟨?_, hab⟩
    funext i
    exact Fin.cases he (fun j => congrFun hfg j) i

private abbrev Item (I : FourPartInstance) := Fin (4 * I.q) × Fin I.q

private def timesUsed (I : FourPartInstance) (S : Finset (Item I)) (i : Fin (4 * I.q)) :=
  (univ.filter fun j => (i,j) ∈ S).card

private def loadAt (I : FourPartInstance) (S : Finset (Item I)) (j : Fin I.q) :=
  ∑ i ∈ univ.filter (fun i => (i,j) ∈ S), I.w i

private lemma expand_sum (I : FourPartInstance) (S : Finset (Item I)) (f : Item I → ℕ) :
    ∑ p ∈ S, f p = ∑ i, ∑ j, if (i,j) ∈ S then f (i,j) else 0 := by
  conv_lhs => rw [← univ_inter S, ← sum_ite_mem, Fintype.sum_prod_type]

private lemma unpack (I : FourPartInstance) (S : Finset (Item I)) :
    I.cSum S = digits I.D (timesUsed I S) (digits I.D (loadAt I S) 0) := by
  unfold cSum FourPartInstance.cons digits
  rw [sum_add_distrib, expand_sum I, expand_sum I, mul_zero, add_zero]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [← sum_filter]
    change (∑ _j ∈ univ.filter (fun j => (i,j) ∈ S), I.D ^ i.val) = _
    rw [sum_const, smul_eq_mul]
    rfl
  · rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← sum_filter, loadAt, sum_mul, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [pow_add]
    ring

private lemma size_four (I : FourPartInstance) (S : Finset (Fin (4 * I.q)))
    (h : ∑ i ∈ S, I.w i = I.T) : S.card = 4 := by
  have hT : 0 < I.T := by
    have hq := I.hq
    have := I.hhigh ⟨0, by omega⟩
    omega
  have hn : S.Nonempty := by
    by_contra! he
    simp [he] at h
    omega
  have lo := sum_lt_sum_of_nonempty hn (fun i _ => I.hlow i)
  have hi := sum_lt_sum_of_nonempty hn (fun i _ => I.hhigh i)
  rw [sum_const, smul_eq_mul, ← mul_sum, h] at lo
  rw [sum_const, smul_eq_mul, ← mul_sum, h] at hi
  have h1 := (Nat.mul_lt_mul_right hT).mp lo
  have h2 := (Nat.mul_lt_mul_right hT).mp hi
  omega

private theorem encoding (I : FourPartInstance) (S : Finset (Fin (4 * I.q) × Fin I.q)) :
    (I.cSum S = I.B ↔
      ∃ σ, I.IsSolution σ ∧ S = Finset.univ.filter (fun p => σ p.1 = p.2)) ∧
    (∀ σ, I.IsSolution σ → S = Finset.univ.filter (fun p => σ p.1 = p.2) →
      I.omegaSum S = I.score σ) := by
  have hb : I.B = digits I.D (fun _ : Fin (4*I.q) => 1) (digits I.D (fun _ : Fin I.q => I.T) 0) := by
    simp only [B, digits, one_mul, mul_zero, add_zero, pow_add, mul_sum]
    exact congrArg (_ + ·) (sum_congr rfl (fun j _ => mul_left_comm _ _ _))
  rw [unpack, hb]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro he
    have hq := I.hq
    have hcount (i) : timesUsed I S i < I.D := by
      unfold timesUsed D
      have := card_le_univ (univ.filter (fun j => (i,j) ∈ S))
      rw [Fintype.card_fin] at this
      omega
    have hload (j) : loadAt I S j < I.D := by
      have hm : loadAt I S j ≤ ∑ i, I.w i := sum_le_sum_of_subset (subset_univ _)
      rw [I.hsum] at hm
      unfold D
      omega
    obtain ⟨hc, hl⟩ := read_digits hcount (fun _ => by unfold D; omega) he
    have hT : I.T ≤ I.q * I.T := Nat.le_mul_of_pos_left I.T hq
    have hweights := (read_digits hload (fun _ => by unfold D; omega) hl).1
    have single (i : Fin (4*I.q)) : ∃ j, (univ.filter fun j => (i,j) ∈ S) = {j} :=
      card_eq_one.mp (congrFun hc i)
    choose σ hσ using single
    have mem (i j) : (i,j) ∈ S ↔ σ i = j := by
      have hm := congrArg (fun U : Finset (Fin I.q) => j ∈ U) (hσ i)
      rw [eq_comm]
      simpa using (Iff.of_eq hm)
    refine ⟨σ, ?_, ?_⟩
    · intro j
      have hj := congrFun hweights j
      simp only [loadAt, mem] at hj
      exact ⟨size_four I _ hj, hj⟩
    · ext ⟨i,j⟩
      simp [mem]
  · rintro ⟨σ, hs, rfl⟩
    have hc : timesUsed I (univ.filter fun p => σ p.1 = p.2) = fun _ => 1 := by
      funext i
      apply card_eq_one.mpr
      refine ⟨σ i, ?_⟩
      ext j
      simp [eq_comm]
    have hl : loadAt I (univ.filter fun p => σ p.1 = p.2) = fun _ => I.T := by
      funext j
      simpa [loadAt] using (hs j).2
    rw [hc, hl]
  · rintro σ _ rfl
    simp [omegaSum, score, sum_filter, Fintype.sum_prod_type, mul_ite]

theorem solution (I : FourPartInstance) (S : Finset (Fin (4 * I.q) × Fin I.q)) :
    (I.cSum S = I.B ↔
      ∃ σ, I.IsSolution σ ∧ S = Finset.univ.filter (fun p => σ p.1 = p.2)) ∧
    (∀ σ, I.IsSolution σ → S = Finset.univ.filter (fun p => σ p.1 = p.2) →
      I.omegaSum S = I.score σ) := by
  exact encoding I S

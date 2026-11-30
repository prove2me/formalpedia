-- Prove2me | solution 1 for ZLIPPadding.Padding.acceptance_criterion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:24:36.718729+00:00
-- url     : https://prove2.me/submissions/f8a79224-540a-4004-a4a9-2ab65b649429

import Definitions.hex_fb.hex_7b.Def_ZLIPPadding_Padding_GramModel

set_option autoImplicit false

open ZLIPPadding.Padding

namespace F1Acc

lemma dvd_foldl_gcd (d : ℕ) (l : List ℕ) (g : ℕ) :
    d ∣ l.foldl Nat.gcd g ↔ d ∣ g ∧ ∀ x ∈ l, d ∣ x := by
  induction l generalizing g with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih, Nat.dvd_gcd_iff]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

lemma dvd_coordGcd {n : ℕ} (d : ℕ) (a : ZVec n) :
    d ∣ coordGcd a ↔ ∀ i, (d : ℤ) ∣ a i := by
  unfold coordGcd
  rw [dvd_foldl_gcd]
  simp only [dvd_zero, true_and, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, Int.natCast_dvd]

lemma coordGcd_dvd_mulVec {n : ℕ} (M : ZMat n) (a : ZVec n) :
    coordGcd a ∣ coordGcd (M.mulVec a) := by
  rw [dvd_coordGcd]
  have h := (dvd_coordGcd (coordGcd a) a).1 dvd_rfl
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (h j) _

lemma coordGcd_mulVec_unimod {n : ℕ} (M : ZMat n) (hM : Unimodular M) (a : ZVec n) :
    coordGcd (M.mulVec a) = coordGcd a := by
  obtain ⟨W, -, hWM⟩ := hM
  apply Nat.dvd_antisymm
  · have := coordGcd_dvd_mulVec W (M.mulVec a)
    rwa [Matrix.mulVec_mulVec, hWM, Matrix.one_mulVec] at this
  · exact coordGcd_dvd_mulVec M a

lemma coordGcd_eq_zero_iff {n : ℕ} (a : ZVec n) : coordGcd a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have := (dvd_coordGcd 0 a).1 (by rw [h])
    funext i; simpa using this i
  · intro h
    apply Nat.eq_zero_of_zero_dvd
    rw [dvd_coordGcd]; intro i; simp [h]

lemma qnorm_eq {n : ℕ} (M : ZMat n) (a : ZVec n) :
    qnorm (M.transpose * M) a = ∑ j, (M.mulVec a) j ^ 2 := by
  unfold qnorm
  have : (∑ i, a i * ((M.transpose * M).mulVec a) i) = a ⬝ᵥ ((M.transpose * M).mulVec a) := rfl
  rw [this, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp [dotProduct, sq]

lemma support_le_sumsq {n : ℕ} (v : ZVec n) : (supportSize v : ℤ) ≤ ∑ j, v j ^ 2 := by
  unfold supportSize
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_le_sum
  intro j _
  split_ifs with h
  · have : 0 < (v j) ^ 2 := by positivity
    omega
  · positivity

lemma supportSize_smul {n : ℕ} (g : ℤ) (hg : g ≠ 0) (v : ZVec n) :
    supportSize (fun j => g * v j) = supportSize v := by
  unfold supportSize
  congr 1
  ext j; simp [hg]

end F1Acc

open F1Acc in
theorem solution (n : ℕ) (hn : 0 < n) (M G : ZMat n)
    (hM : Unimodular M) (hG : G = M.transpose * M) (a : ZVec n) :
    ((screen G a).isSome ↔ supportSize (M.mulVec a) = 1) ∧
    (∀ a₀, screen G a = some a₀ → UnitAnswer G a₀) := by
  subst hG
  refine ⟨?_, ?_⟩
  swap
  · intro a₀ h
    unfold screen at h
    split_ifs at h with h1 h2
    · cases h; exact h2
  by_cases ha : a = 0
  · subst ha
    simp only [screen, if_true, Option.isSome_none, Bool.false_eq_true, false_iff]
    unfold supportSize; simp
  set g := coordGcd a with hgdef
  have hg0 : g ≠ 0 := fun h => ha ((coordGcd_eq_zero_iff a).1 h)
  have hgi : ∀ i, (g : ℤ) ∣ a i := (dvd_coordGcd g a).1 dvd_rfl
  set p := primitive a with hpdef
  have hap : a = fun i => (g : ℤ) * p i := by
    funext i; simp only [hpdef, primitive, ← hgdef]
    rw [mul_comm]; exact (Int.ediv_mul_cancel (hgi i)).symm
  have hMa : M.mulVec a = fun j => (g : ℤ) * (M.mulVec p) j := by
    conv_lhs => rw [hap]
    have : (fun i => (g : ℤ) * p i) = (g : ℤ) • p := rfl
    rw [this, Matrix.mulVec_smul]; rfl
  have hsupp : supportSize (M.mulVec a) = supportSize (M.mulVec p) := by
    rw [hMa]; exact supportSize_smul _ (by exact_mod_cast hg0) _
  have hscreen : (screen (M.transpose * M) a).isSome ↔ qnorm (M.transpose * M) p = 1 := by
    unfold screen; simp only [ha, if_false]
    split_ifs with h <;> simp [h, hpdef]
  rw [hscreen, hsupp, qnorm_eq]
  constructor
  · intro h1
    have hle := support_le_sumsq (M.mulVec p)
    rw [h1] at hle
    have hne : M.mulVec p ≠ 0 := by
      intro h0; rw [h0] at h1; simp at h1
    have hpos : 0 < supportSize (M.mulVec p) := by
      unfold supportSize
      rw [Finset.card_pos]
      by_contra hc
      apply hne; funext j
      by_contra hj
      exact hc ⟨j, by simpa using hj⟩
    omega
  · intro h1
    -- gcd p = 1
    have hp1 : coordGcd p = 1 := by
      apply Nat.dvd_one.1
      -- d := coordGcd p ; d * g ∣ a i for all i, hence d*g ∣ g
      have hd : ∀ i, (coordGcd p : ℤ) ∣ p i := (dvd_coordGcd _ p).1 dvd_rfl
      have hdg : coordGcd p * g ∣ coordGcd a := by
        rw [dvd_coordGcd]
        intro i
        have hai : a i = (g : ℤ) * p i := congrFun hap i
        rw [hai]; push_cast
        rw [mul_comm ((coordGcd p : ℤ))]
        exact mul_dvd_mul_left _ (hd i)
      rw [← hgdef] at hdg
      exact Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero hg0) (by rw [one_mul]; exact hdg)
    have hp0 : p ≠ 0 := by
      intro h0; rw [← coordGcd_eq_zero_iff] at h0; omega
    have hc1 : coordGcd (M.mulVec p) = 1 := by
      rw [coordGcd_mulVec_unimod M hM p, hp1]
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
    have hz : ∀ j, j ≠ i → (M.mulVec p) j = 0 := by
      intro j hj
      by_contra hne
      have : j ∈ Finset.univ.filter (fun k => (M.mulVec p) k ≠ 0) := by simp [hne]
      rw [hi] at this; simp at this; exact hj this
    have hnz : (M.mulVec p) i ≠ 0 := by
      have : i ∈ Finset.univ.filter (fun k => (M.mulVec p) k ≠ 0) := by rw [hi]; simp
      simpa using this
    have habs : ((M.mulVec p) i).natAbs ∣ 1 := by
      rw [← hc1, dvd_coordGcd]
      intro j
      by_cases hj : j = i
      · subst hj; exact Int.natAbs_dvd.2 dvd_rfl
      · rw [hz j hj]; exact dvd_zero _
    have h1' : ((M.mulVec p) i).natAbs = 1 := Nat.dvd_one.1 habs
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hz j hj]; simp) (by simp)]
    have := Int.natAbs_eq ((M.mulVec p) i)
    rw [h1'] at this
    rcases this with h | h <;> rw [h] <;> norm_num

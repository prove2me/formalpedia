-- Prove2me | solution 1 for MixedPB.seq_phragmen_fails_alpha_ejr_plus_for_every_alpha
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:05:11.890358+00:00
-- url     : https://prove2.me/submissions/b19e7e7b-2d56-4d18-b0dc-b81a5f7e6744

import Theorems.hex_5a.hex_fe.Thm_MixedPB_exists_seq_phragmen_outcome
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
set_option autoImplicit false
open MixedPB

namespace PhragAny

/-- `K` voters; projects `0, …, K²-1` are private (project `q` belongs to voter `q / K`), each of
cost `1`; project `K²` (the last one) is approved by everybody and costs `K + 1`; `B = K²`. -/
noncomputable def inst (K : ℕ) (hK : 1 ≤ K) : Instance K (Fin (K * K + 1)) where
  budget := (K : ℝ) * K
  approvals := fun i => Finset.univ.filter (fun q => q.val = K * K ∨ q.val / K = i.val)
  cost := fun q => if q.val = K * K then (K : ℝ) + 1 else 1
  n_pos := hK
  budget_pos := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    nlinarith
  cost_pos := fun q => by split_ifs <;> positivity
  support_nonempty := fun q => by
    by_cases hq : q.val = K * K
    · exact ⟨⟨0, hK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hq]⟩⟩
    · have hlt : q.val < K * K := lt_of_le_of_ne (Nat.lt_succ_iff.mp q.isLt) hq
      exact ⟨⟨q.val / K, Nat.div_lt_of_lt_mul hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩

variable {K : ℕ} {hK : 1 ≤ K}

lemma hB : (inst K hK).budget = (K : ℝ) * K := rfl

lemma last_val : (Fin.last (K * K)).val = K * K := Fin.val_last _

lemma ne_last_iff (q : Fin (K * K + 1)) : q ≠ Fin.last (K * K) ↔ q.val ≠ K * K := by
  rw [Ne, Fin.ext_iff, last_val]

lemma cost_last : (inst K hK).cost (Fin.last (K * K)) = (K : ℝ) + 1 := by
  simp [inst]

lemma cost_priv (q : Fin (K * K + 1)) (hq : q.val ≠ K * K) : (inst K hK).cost q = 1 := by
  simp [inst, hq]

lemma supp_last : supporters (inst K hK) (Fin.last (K * K)) = Finset.univ := by
  ext i; simp [supporters, inst]

lemma lt_of_ne (q : Fin (K * K + 1)) (hq : q.val ≠ K * K) : q.val < K * K :=
  lt_of_le_of_ne (Nat.lt_succ_iff.mp q.isLt) hq

/-- The owner of a private project. -/
def owner (q : Fin (K * K + 1)) (hq : q.val ≠ K * K) : Fin K :=
  ⟨q.val / K, Nat.div_lt_of_lt_mul (lt_of_ne q hq)⟩

lemma supp_priv (q : Fin (K * K + 1)) (hq : q.val ≠ K * K) :
    supporters (inst K hK) q = {owner q hq} := by
  ext i
  simp only [supporters, inst, Finset.mem_filter, Finset.mem_univ, true_and, hq, false_or,
    Finset.mem_singleton, owner, Fin.ext_iff]
  exact eq_comm

/-- The `j`-th private project of voter `i`. -/
def priv (i j : Fin K) : Fin (K * K + 1) :=
  ⟨K * i.val + j.val, by
    have h1 := i.isLt; have h2 := j.isLt
    have : K * (i.val + 1) ≤ K * K := Nat.mul_le_mul_left K h1
    nlinarith⟩

lemma priv_div (i j : Fin K) : (priv i j).val / K = i.val := by
  have hK0 : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (Nat.one_le_iff_ne_zero.mpr
    (Nat.pos_iff_ne_zero.mp (lt_of_le_of_lt (Nat.zero_le _) j.isLt)))
  simp only [priv]
  rw [Nat.mul_add_div hK0, Nat.div_eq_of_lt j.isLt, add_zero]

lemma priv_ne (i j : Fin K) : (priv i j).val ≠ K * K := by
  have h1 := i.isLt; have h2 := j.isLt
  have : K * (i.val + 1) ≤ K * K := Nat.mul_le_mul_left K h1
  simp only [priv]; nlinarith

lemma priv_inj (i : Fin K) : Function.Injective (priv i) := by
  intro j1 j2 h
  simp only [priv, Fin.ext_iff] at h
  exact Fin.ext (by omega)

/-- Number of voter `i`'s private projects in `S`. -/
def cnt (S : Finset (Fin (K * K + 1))) (i : Fin K) : ℕ :=
  (S.filter (fun q => q.val / K = i.val)).card

/-- The run invariant: the common project is not bought and every load counts the voter's
private projects. -/
def Inv (ℓ : Fin K → ℝ) (S : Finset (Fin (K * K + 1))) : Prop :=
  Fin.last (K * K) ∉ S ∧ ∀ i, ℓ i = (cnt S i : ℝ)

lemma cost_no_last (S : Finset (Fin (K * K + 1))) (hS : Fin.last (K * K) ∉ S) :
    costSet (inst K hK) S = S.card := by
  unfold costSet
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)), Finset.sum_const, nsmul_eq_mul, mul_one]
  intro q hq
  exact cost_priv q ((ne_last_iff q).mp (fun h => hS (h ▸ hq)))

lemma card_eq_sum_cnt (S : Finset (Fin (K * K + 1))) (hS : Fin.last (K * K) ∉ S) :
    S.card = ∑ i : Fin K, cnt S i := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun q : Fin (K * K + 1) => q.val / K)
    (t := Finset.range K)]
  · rw [Finset.sum_range]; rfl
  · intro q hq
    have hq' : q.val ≠ K * K := (ne_last_iff q).mp (fun h => hS (h ▸ hq))
    exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (lt_of_ne q hq'))

lemma exists_free_priv (S : Finset (Fin (K * K + 1))) (i : Fin K) (h : cnt S i < K) :
    ∃ j, priv i j ∉ S := by
  by_contra hall
  push_neg at hall
  have hsub : (Finset.univ.image (priv i)) ⊆ S.filter (fun q => q.val / K = i.val) := by
    intro q hq
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_filter.mpr ⟨hall j, priv_div i j⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (priv_inj i), Finset.card_univ, Fintype.card_fin] at this
  unfold cnt at h
  omega

lemma max_eq_one {x : ℝ} (h : max 0 x = 1) : x = 1 := by
  rcases le_total 0 x with hx | hx
  · rwa [max_eq_right hx] at h
  · rw [max_eq_left hx] at h; norm_num at h

/-- In any state satisfying the invariant, the common project is never the next purchase. -/
lemma not_last (ℓ : Fin K → ℝ) (S : Finset (Fin (K * K + 1))) (hinv : Inv ℓ S) (t : ℝ)
    (haff : AffordableAt (inst K hK) (inst K hK).budget S (Fin.last (K * K)))
    (ht : phragmenEarned (inst K hK) ℓ (Fin.last (K * K)) t = (inst K hK).cost (Fin.last (K * K)))
    (hmin : ∀ q, AffordableAt (inst K hK) (inst K hK).budget S q → ∀ s < t,
      phragmenEarned (inst K hK) ℓ q s < (inst K hK).cost q) : False := by
  obtain ⟨hS, hℓ⟩ := hinv
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ ℓ Finset.univ_nonempty
  set L := ℓ i0 with hL
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  -- the budget is not yet exhausted
  have hcost := haff.2
  rw [cost_no_last S hS, cost_last, hB] at hcost
  have hcard : (S.card : ℝ) = ∑ i : Fin K, ℓ i := by
    rw [card_eq_sum_cnt S hS]; push_cast
    exact Finset.sum_congr rfl fun i _ => (hℓ i).symm
  have hsumL : (K : ℝ) * L ≤ ∑ i : Fin K, ℓ i := by
    have := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin K))) => hi0 i (Finset.mem_univ _))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  have hLK : L < K := by
    by_contra hc; push_neg at hc
    nlinarith
  have hcnt : cnt S i0 < K := by
    have : ((cnt S i0 : ℕ) : ℝ) < K := by rw [← hℓ i0]; exact hLK
    exact_mod_cast this
  obtain ⟨j, hj⟩ := exists_free_priv S i0 hcnt
  set q0 := priv i0 j
  have hq0 : q0.val ≠ K * K := priv_ne i0 j
  have haff0 : AffordableAt (inst K hK) (inst K hK).budget S q0 := by
    refine ⟨hj, ?_⟩
    rw [cost_no_last S hS, cost_priv q0 hq0, hB]; linarith
  have hown : owner q0 hq0 = i0 := Fin.ext (priv_div i0 j)
  -- the common project needs time beyond `L + 1`
  have htL : L + 1 < t := by
    by_contra hc; push_neg at hc
    unfold phragmenEarned at ht
    rw [supp_last, cost_last] at ht
    have hle : ∑ i : Fin K, max 0 (t - ℓ i) ≤ ∑ _i : Fin K, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => max_le zero_le_one (by linarith [hi0 i (Finset.mem_univ _)])
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hle
    linarith
  have := hmin q0 haff0 (L + 1) htL
  unfold phragmenEarned at this
  rw [supp_priv q0 hq0, Finset.sum_singleton, hown, cost_priv q0 hq0, ← hL] at this
  norm_num at this

lemma main (ℓ : Fin K → ℝ) (S : Finset (Fin (K * K + 1))) (ℓf : Fin K → ℝ)
    (T : Finset (Fin (K * K + 1)))
    (h : SeqPhragmenRun (inst K hK) (inst K hK).budget ℓ S ℓf T) : Inv ℓ S → Inv ℓf T := by
  induction h with
  | stop ℓ S _ => exact id
  | step ℓ S ℓf T q t haff ht hmin hrest ih =>
    intro hinv
    apply ih
    by_cases hq : q.val = K * K
    · have : q = Fin.last (K * K) := Fin.ext (by rw [last_val]; exact hq)
      subst this
      exact (not_last ℓ S hinv t haff ht hmin).elim
    · obtain ⟨hS, hℓ⟩ := hinv
      have hqS : q ∉ S := haff.1
      unfold phragmenEarned at ht
      rw [supp_priv q hq, Finset.sum_singleton, cost_priv q hq] at ht
      have ht' : t = ℓ (owner q hq) + 1 := by linarith [max_eq_one ht]
      refine ⟨?_, fun i => ?_⟩
      · rw [Finset.mem_insert, not_or]
        exact ⟨fun h => hq (by rw [← h, last_val]), hS⟩
      · unfold phragmenUpdate cnt
        rw [supp_priv q hq, Finset.filter_insert]
        by_cases hi : i = owner q hq
        · subst hi
          have hown : q.val / K = (owner q hq).val := rfl
          rw [if_pos (Finset.mem_singleton_self _), if_pos hown,
            Finset.card_insert_of_notMem (fun h => hqS (Finset.mem_filter.mp h).1),
            max_eq_right (by linarith), ht', hℓ]
          unfold cnt; push_cast; ring
        · have hown : ¬ q.val / K = i.val := fun h => hi (Fin.ext h.symm)
          rw [if_neg (by rw [Finset.mem_singleton]; exact hi), if_neg hown, hℓ]
          rfl

lemma sat_le (Q : Finset (Fin (K * K + 1))) (hQ : Fin.last (K * K) ∉ Q) (i : Fin K) :
    costSatisfaction (inst K hK) i Q ≤ K := by
  have hQ' : Fin.last (K * K) ∉ Q ∩ (inst K hK).approvals i := fun h =>
    hQ (Finset.mem_inter.mp h).1
  unfold costSatisfaction
  rw [cost_no_last _ hQ']
  have hsub : Q ∩ (inst K hK).approvals i ⊆ Finset.univ.image (priv i) := by
    intro q hq
    obtain ⟨hqQ, hqA⟩ := Finset.mem_inter.mp hq
    have hq' : q.val ≠ K * K := (ne_last_iff q).mp (fun h => hQ (h ▸ hqQ))
    have hdiv : q.val / K = i.val := by
      simp only [inst, Finset.mem_filter, Finset.mem_univ, true_and, hq', false_or] at hqA
      exact hqA
    have hK0 : 0 < K := lt_of_lt_of_le Nat.zero_lt_one hK
    refine Finset.mem_image.mpr ⟨⟨q.val % K, Nat.mod_lt _ hK0⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    simp only [priv]
    rw [← hdiv]; exact Nat.div_add_mod q.val K
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (priv_inj i), Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this

end PhragAny

open PhragAny in
theorem solution (α : ℝ) (hα : 0 < α) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q) ∧
      ∀ Q, IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q → ¬ EJRPlus I α Q := by
  set K := max (⌈3 / α⌉₊) 1 with hKdef
  have hK : 1 ≤ K := le_max_right _ _
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h3 : 3 / α ≤ K := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_left _ _)
  have hαK : 3 ≤ α * K := by rw [div_le_iff₀ hα] at h3; linarith
  refine ⟨K, K * K + 1, inst K hK, ?_, ?_⟩
  · obtain ⟨Q, hQ, -⟩ := exists_seq_phragmen_outcome (inst K hK) (inst K hK).budget
      (fun _ => 0) ∅
    exact ⟨Q, hQ⟩
  · rintro Q ⟨ℓf, h⟩ hejr
    have hinv0 : Inv (K := K) (fun _ => (0 : ℝ)) ∅ :=
      ⟨Finset.notMem_empty _, fun i => by simp [cnt]⟩
    have hQ := (main _ _ _ _ h hinv0).1
    have hmem : Fin.last (K * K) ∈ commonApproved (inst K hK) Finset.univ \ Q := by
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i _ => ?_⟩, hQ⟩
      simp [inst]
    have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    obtain ⟨i, -, hlt⟩ := hejr Finset.univ Finset.univ_nonempty _ hmem
    rw [Finset.card_univ, Fintype.card_fin, hB, cost_last] at hlt
    have hs := sat_le (hK := hK) Q hQ i
    have hK0 : (0 : ℝ) < K := by linarith
    have : α * K * (K * K) / K = α * K * K := by field_simp
    rw [this] at hlt
    nlinarith

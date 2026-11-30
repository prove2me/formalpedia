-- Prove2me | solution 1 for FoundationsML.MultiClass.kernel_class_mono
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:46:04.158103+00:00
-- url     : https://prove2.me/submissions/4c933ce7-db95-44b1-8a5b-3d48ac073b4b

import Mathlib
import Definitions.hex_16.hex_68.Def_FoundationsML_MultiClass_KernelHypothesisClass

open FoundationsML.MultiClass

lemma lp_mono {k : ℕ} (a : Fin k → ℝ) (ha : ∀ l, 0 ≤ a l) (p q : ℝ) (hp : 0 < p) (hpq : p ≤ q) :
    (∑ l, a l ^ q) ^ (1 / q) ≤ (∑ l, a l ^ p) ^ (1 / p) := by
  have hq : 0 < q := hp.trans_le hpq
  set T := (∑ l, a l ^ p) ^ (1 / p) with hT
  have hsp : 0 ≤ ∑ l, a l ^ p := Finset.sum_nonneg fun l _ => Real.rpow_nonneg (ha l) _
  have hTp : T ^ p = ∑ l, a l ^ p := by
    rw [hT, ← Real.rpow_mul hsp, one_div_mul_cancel hp.ne', Real.rpow_one]
  have hT0 : 0 ≤ T := Real.rpow_nonneg hsp _
  have hle : ∀ l, a l ≤ T := by
    intro l
    have h1 : a l = (a l ^ p) ^ (1 / p) := by
      rw [← Real.rpow_mul (ha l), mul_one_div_cancel hp.ne', Real.rpow_one]
    rw [h1, hT]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (ha l) _)
      (Finset.single_le_sum (f := fun l => a l ^ p) (fun l _ => Real.rpow_nonneg (ha l) _)
        (Finset.mem_univ l)) (by positivity)
  rcases hT0.eq_or_lt with hTz | hTpos
  · have hz : ∀ l, a l = 0 := fun l => le_antisymm (hTz ▸ hle l) (ha l)
    have : ∑ l, a l ^ q = 0 := Finset.sum_eq_zero fun l _ => by rw [hz l, Real.zero_rpow hq.ne']
    rw [this, Real.zero_rpow (by positivity)]
    exact hT0
  · have hsum : ∑ l, (a l / T) ^ q ≤ 1 := by
      calc ∑ l, (a l / T) ^ q ≤ ∑ l, (a l / T) ^ p := Finset.sum_le_sum fun l _ =>
            Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (ha l) hT0)
              ((div_le_one hTpos).2 (hle l)) hp.le hpq
        _ = (∑ l, a l ^ p) / T ^ p := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun l _ => Real.div_rpow (ha l) hT0 _
        _ = 1 := by rw [hTp]; exact div_self (by rw [← hTp]; positivity)
    have hsq : ∑ l, a l ^ q ≤ T ^ q := by
      have e : ∑ l, (a l / T) ^ q = (∑ l, a l ^ q) / T ^ q := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun l _ => Real.div_rpow (ha l) hT0 _
      rw [e, div_le_one (by positivity)] at hsum
      exact hsum
    calc (∑ l, a l ^ q) ^ (1 / q) ≤ (T ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun l _ => Real.rpow_nonneg (ha l) _) hsq
            (by positivity)
      _ = T := by rw [← Real.rpow_mul hT0, mul_one_div_cancel hq.ne', Real.rpow_one]

theorem solution {X Hb : Type*} [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb]
    (Φ : X → Hb) (k : ℕ) (p q Λ : ℝ) (hp : 1 ≤ p) (hpq : p ≤ q) :
    KernelHypothesisClass Φ k p Λ ⊆ KernelHypothesisClass Φ k q Λ := by
  rintro h ⟨W, hW, rfl⟩
  refine ⟨W, le_trans ?_ hW, rfl⟩
  unfold GroupNormLp
  exact lp_mono (fun l => ‖W l‖) (fun l => norm_nonneg _) p q (by linarith) hpq

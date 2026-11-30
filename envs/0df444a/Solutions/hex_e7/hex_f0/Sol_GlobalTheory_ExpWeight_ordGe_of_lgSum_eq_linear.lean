-- Prove2me | solution 1 for GlobalTheory.ExpWeight.ordGe_of_lgSum_eq_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:21:57.715061+00:00
-- url     : https://prove2.me/submissions/680ecc6d-5ff9-4de3-8469-b0d1a6defdb9

import Mathlib
import Definitions.hex_6c.hex_d5.Def_ReciprocityTheory_DualLattices_DetPolyMulCayleyOmegaPow
import Definitions.hex_05.hex_da.Def_ReciprocityTheory_DualLattices_VEqZeroOfPowEqOne
import Definitions.hex_04.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuation
import Definitions.hex_60.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OrdGeOfLgSumEqLinear
import Theorems.hex_39.hex_1f.Thm_GlobalTheory_ExpWeight_OrdBelow_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh
open GlobalTheory GlobalTheory.ExpWeight
open MvPowerSeries
variable {C : Type} [Field C] {M : ℕ}
namespace GlobalTheory.ExpWeight
theorem _root_.solution :
  (∀ (C : Type) [Field C] [CharZero C] (v : AddValuation C (WithTop ℝ)) (l : ℕ), l.Prime → v (l : C) = 1 → ∀ (d M : ℕ) (al : Fin d → ℕ → Fin d → C) (z : Fin d → Fin M → C) (t : Fin d → MvPowerSeries (Fin M) C),
    (∀ c e, al c 0 e = if c = e then 1 else 0) → (∀ c (n : ℕ) e, ((-(n : ℝ) : ℝ) : WithTop ℝ) ≤ v (al c n e)) → (∀ c j, 0 ≤ v (z c j)) →
    (∀ c, MvPowerSeries.constantCoeff (t c) = 0) → (∀ e, lgSum l al t e = ∑ j, MvPowerSeries.C (z e j) * MvPowerSeries.X j) →
    ∀ c, OrdGe v (fun _ => 1 / ((l : ℝ) - 1)) (t c) (1 / ((l : ℝ) - 1))) := by
  intro C _ _ v l hl _ d M al z t h0 hal hz ht hlg
  classical
  set ρ : ℝ := 1 / ((l : ℝ) - 1) with hρ
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl.two_le
  have hρ1 : ρ * ((l : ℝ) - 1) = 1 := by
    rw [hρ]; field_simp [show (l : ℝ) - 1 ≠ 0 by linarith]
  have hρ0 : 0 < ρ := by rw [hρ]; apply one_div_pos.2; linarith
  have key : ∀ D : ℕ, ∀ c, OrdBelow v ρ D (t c) ρ := by
    intro D
    induction D with
    | zero => intro c α hα; omega
    | succ D ih =>
      intro e α hα
      have h1 : coeff α (lgSum l al t e) = coeff α (∑ j, MvPowerSeries.C (z e j) * MvPowerSeries.X j) := by
        rw [hlg e]
      have h2 : coeff α (lgSum l al t e) =
          ∑ n ∈ Finset.range (Finsupp.degree α + 1), ∑ a, al a n e * coeff α (t a ^ (l ^ n)) := rfl
      rw [h2, Finset.sum_range_succ'] at h1
      have h3 : ∑ a, al a 0 e * coeff α (t a ^ (l ^ 0)) = coeff α (t e) := by
        simp [h0]
      rw [h3] at h1
      rw [eq_sub_of_add_eq' h1]
      refine v.map_le_sub ?_ ?_
      · rw [map_sum]
        refine v.map_le_sum fun j _ => ?_
        rw [coeff_C_mul, coeff_X]
        split_ifs with hj
        · rw [hj, mul_one]
          simpa using hz e j
        · rw [mul_zero, v.map_zero]; exact le_top
      · refine v.map_le_sum fun n _ => v.map_le_sum fun a _ => ?_
        have hN : 2 ≤ l ^ (n + 1) := le_trans hl.two_le (Nat.le_self_pow (by omega) l)
        have h4 := (ih a).pow (ht a) hN α hα
        rw [v.map_mul]
        refine le_trans ?_ (add_le_add (hal a (n + 1) e) h4)
        rw [← WithTop.coe_add, WithTop.coe_le_coe]
        have hb := one_add_mul_sub_le_pow (a := (l : ℝ)) (by linarith) (n + 1)
        have hb' := mul_le_mul_of_nonneg_left hb hρ0.le
        push_cast at hb' ⊢
        have : ρ * (1 + ((n : ℝ) + 1) * (l - 1)) = ρ + (n + 1) := by
          linear_combination ((n : ℝ) + 1) * hρ1
        linarith
  intro c α
  have h := key (Finsupp.degree α + 1) c α (by omega)
  refine le_trans (le_of_eq ?_) h
  congr 2
  rw [Finsupp.degree_eq_sum, ← Finset.mul_sum]
  push_cast
  rfl
end GlobalTheory.ExpWeight

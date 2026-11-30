-- Prove2me | solution 1 for GlobalTheory.PTypicalTangent.root_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:34:33.313821+00:00
-- url     : https://prove2.me/submissions/2d0255cc-1e56-42cb-8118-c768c5b785d8

import Mathlib
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_ca.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtRescaleGood
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_31.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPTypicalTangent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PTypicalTangent
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
open Classical
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}
namespace GlobalTheory.PTypicalTangent
theorem _root_.solution {ζ : C} {l : ℕ} (hζ : IsPrimitiveRoot ζ l) (m : ℕ) :
    ∑ j : Fin l, (ζ ^ (j : ℕ)) ^ m = if l ∣ m then (l : C) else 0 := by
  have e : ∀ j : ℕ, (ζ ^ j) ^ m = (ζ ^ m) ^ j := fun j => by
    rw [← pow_mul, ← pow_mul, mul_comm]
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun j => (ζ ^ m) ^ j) l]
  split_ifs with hd
  · rw [(hζ.pow_eq_one_iff_dvd m).2 hd]
    simp
  · have hne : ζ ^ m - 1 ≠ 0 := sub_ne_zero.2 fun h1 => hd ((hζ.pow_eq_one_iff_dvd m).1 h1)
    have hg := geom_sum_mul (ζ ^ m) l
    rw [← pow_mul, mul_comm m l, pow_mul, hζ.pow_eq_one, one_pow, sub_self] at hg
    exact (mul_eq_zero.1 hg).resolve_right hne
end GlobalTheory.PTypicalTangent

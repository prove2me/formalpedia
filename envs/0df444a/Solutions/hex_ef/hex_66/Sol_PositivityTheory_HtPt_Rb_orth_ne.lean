-- Prove2me | solution 1 for PositivityTheory.HtPt.Rb.orth_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:24:33.219721+00:00
-- url     : https://prove2.me/submissions/ab08f0e5-e4ae-406f-b9ab-93dc6a56e6d3

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_d3.hex_15.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbFund
import Definitions.hex_20.hex_f7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbProj
import Theorems.hex_59.hex_d7.Thm_PositivityTheory_HtPt_Rb_sum_units_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rb
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {F : Type} [Field F] [Fintype F] [DecidableEq F] {N : Type} [AddCommGroup N] [Module F N]
namespace PositivityTheory.HtPt.Rb
theorem _root_.solution [IsDomain R] {χ ψ : MulChar F R} (h : χ ≠ ψ) :
    ∑ a : Fˣ, χ⁻¹ (a : F) * ψ (a : F) = 0 := by
  have hne : χ⁻¹ * ψ ≠ 1 := fun h' => h (inv_mul_eq_one.1 h')
  calc ∑ a : Fˣ, χ⁻¹ (a : F) * ψ (a : F) = ∑ a : Fˣ, (χ⁻¹ * ψ) (a : F) := by
        simp only [MulChar.mul_apply]
    _ = 0 := by
        rw [sum_units_eq]
        exact MulChar.sum_eq_zero_of_ne_one hne
end PositivityTheory.HtPt.Rb

-- Prove2me | solution 1 for PositivityTheory.HtPt.Rb.proj_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:39:34.184804+00:00
-- url     : https://prove2.me/submissions/011d1ce6-e24c-4976-8019-d215a63a6942

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_d3.hex_15.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbFund
import Definitions.hex_20.hex_f7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbProj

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
theorem _root_.solution {w : R} (hw : algebraMap R C w = (Fintype.card Fˣ : C)⁻¹)
    (χ : MulChar F R) (g : N → C) :
    proj χ g = w • ∑ a : Fˣ, χ⁻¹ (a : F) • fun x => g ((a : F) • x) := by
  funext x
  simp [proj, Algebra.smul_def, hw, Finset.sum_apply]
end PositivityTheory.HtPt.Rb

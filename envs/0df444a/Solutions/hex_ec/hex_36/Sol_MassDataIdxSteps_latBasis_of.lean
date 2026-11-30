-- Prove2me | solution 1 for MassDataIdxSteps.latBasis_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:01:13.062953+00:00
-- url     : https://prove2.me/submissions/0587df9c-4272-4f7a-a72f-ad91336493af

import Mathlib
import Definitions.hex_67.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StRedOfSplitLat
import Definitions.hex_d7.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatBasisAllOf
import Theorems.hex_19.hex_53.Thm_MassDataIdxSteps_dual_basis_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open scoped TensorProduct Matrix
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
namespace MassDataIdxSteps
theorem _root_.solution (hS : LatSplitP X p θ) (hF : LatFreeP X p θ) (hD : LatDualP X p θ) :
    ∃ P, LatBasis X p θ P := by
  obtain ⟨P, hP⟩ := hF
  refine ⟨P, fun x => ?_⟩
  rw [hS x, hD, hP]
  refine and_congr Iff.rfl ?_
  rw [← dual_basis_iff (OpX X p) P (J1 X p θ)]
  exact ⟨fun h y hy => h y ((hP y).2 hy), fun h y hy => h y ((hP y).1 hy)⟩
end MassDataIdxSteps

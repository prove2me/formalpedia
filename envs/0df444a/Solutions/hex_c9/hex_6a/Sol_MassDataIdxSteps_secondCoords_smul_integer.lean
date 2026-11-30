-- Prove2me | solution 1 for MassDataIdxSteps.secondCoords_smul_integer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:01:53.2763+00:00
-- url     : https://prove2.me/submissions/6bd64357-55aa-4557-9ff4-848b8dab06d3

import Definitions.hex_f3.hex_df.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsSub
import Definitions.hex_58.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsTensorSmul
import Definitions.hex_18.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsSmulInteger
import Theorems.hex_d4.hex_a5.Thm_MassDataIdxSteps_smulO_eq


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
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl Matrix
  MassDataIdxFrA
open scoped TensorProduct Pointwise
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
  (Q : GL (IdxD D) (FpX X p))
namespace MassDataIdxSteps
theorem _root_.solution (c : OvA X p) (v : Fin X.B.I.n → TpX X p) :
    crd2 X p θ Q (c • v) = c • crd2 X p θ Q v := by
  rw [smulO_eq]
  show crd2 X p θ Q ((c : FpX X p) • v) = (c : FpX X p) • crd2 X p θ Q v
  unfold crd2
  rw [LinearMap.map_smul, show ((c : FpX X p) • pr2 θ v) ∘ (idxEquiv X).symm =
    (c : FpX X p) • (pr2 θ v ∘ (idxEquiv X).symm) from rfl, Matrix.mulVec_smul, Matrix.mulVec_smul]
end MassDataIdxSteps

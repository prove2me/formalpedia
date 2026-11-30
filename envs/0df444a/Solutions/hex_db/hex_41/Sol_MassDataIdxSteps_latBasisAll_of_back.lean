-- Prove2me | solution 1 for MassDataIdxSteps.latBasisAll_of_back
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:46:46.432784+00:00
-- url     : https://prove2.me/submissions/59e1b625-1fd3-4644-99ff-2f9c4ed8df39

import Mathlib
import Definitions.hex_a0.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondEmbeddingEqStar
import Definitions.hex_87.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatBasisAllOfBack
import Theorems.hex_48.hex_08.Thm_MassDataIdxSteps_latDual_of
import Theorems.hex_05.hex_db.Thm_MassDataIdxSteps_latBasisAll_of
import Theorems.hex_dd.hex_95.Thm_MassDataIdxSteps_latFree_holds
import Theorems.hex_5c.hex_40.Thm_MassDataIdxSteps_latSplit_of
import Theorems.hex_00.hex_ea.Thm_MassDataIdxSteps_unitElt_holds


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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets NumberField IsDedekindDomain Formalism.BasicNotions
  Formalism.L2.SG.HidaSetting
open scoped TensorProduct Matrix
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
namespace MassDataIdxSteps
theorem _root_.solution
    (hB : ∀ θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p, IsSplitEquiv X p θ → DualBack X p θ) :
    LatBasisAll X p :=
  latBasisAll_of X p (fun θ hθ => latSplit_of X p θ (unitElt_holds X p θ hθ)) (fun θ _ => latFree_holds X p θ)
    (fun θ hθ => latDual_of X p θ hθ (hB θ hθ))
end MassDataIdxSteps

-- Prove2me | solution 1 for MassDataIdxSteps.firstForm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:25:40.821375+00:00
-- url     : https://prove2.me/submissions/58aa0111-af54-41d4-971c-0674ce558719

import Mathlib
import Definitions.hex_65.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FirstRaisingMemEquivariant
import Definitions.hex_a0.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondEmbeddingEqStar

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
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
namespace MassDataIdxSteps
theorem _root_.solution (a b : Fin X.B.I.n) : J1 X p θ a b = iota1 X p θ (X.B.I.J a b) := rfl
end MassDataIdxSteps

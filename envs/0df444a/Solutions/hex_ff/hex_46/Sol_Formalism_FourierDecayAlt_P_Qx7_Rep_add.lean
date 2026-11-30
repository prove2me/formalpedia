-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx7.Rep.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:32:45.074395+00:00
-- url     : https://prove2.me/submissions/1e4b96dd-328f-4ebe-b79b-a8d699b37d76

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_31.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RttUpperRelationsFromDescent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx7
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (β : ℂ) (n : ℤ) (l : Fin r)
variable {β n l}
namespace Formalism.FourierDecayAlt.P.Qx7
namespace Rep
theorem _root_.solution {G : Set (Mx k r)} {Φ Φ' : Fn k r E} {L L' : List (Term k r E)} (h : Rep β n l G Φ L)
    (h' : Rep β n l G Φ' L') : Rep β n l G (Φ + Φ') (L ++ L') := by
  intro c hc g hg
  show Φ c g + Φ' c g = _
  rw [h c hc g hg, h' c hc g hg, ev_append]
end Rep
end Formalism.FourierDecayAlt.P.Qx7

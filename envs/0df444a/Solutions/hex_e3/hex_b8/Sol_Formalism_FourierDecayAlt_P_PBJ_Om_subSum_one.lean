-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Om.subSum_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:20:18.186469+00:00
-- url     : https://prove2.me/submissions/b22e96c0-018b-45bf-aa45-3d8d5a965eb5

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Om
namespace Formalism.FourierDecayAlt.P.PBJ.Om
theorem _root_.solution {m : ℕ} : G.subSum (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) = 0 := by
  unfold G.subSum
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Matrix.one_apply_ne (ne_of_gt Fin.castSucc_lt_succ)]
end Formalism.FourierDecayAlt.P.PBJ.Om

-- Prove2me | Theorems.hex_39.hex_30.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_xiE_apply
-- name    : Formalism.FourierDecayAlt.P.PBJ.Fub.xiE_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:09:39.212335+00:00
-- url     : https://prove2.me/theorems/39305223-b238-5750-877b-aeb782a14269
-- title:
--   Fub: xi E apply
-- statement:
--   The Fub construction uses the xi E apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FubiniHeadLastPart.lean#L565-L568
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FubiniHeadLastPart.lean#L565-L568

import Definitions.hex_5d.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostDensOfParts
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_2a.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCellsOfParts
import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Theorems.hex_bf.hex_ad.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_xiE_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Fub
variable {p s : ℕ}
variable (σh : Equiv.Perm (Fin p)) (σb : Equiv.Perm (Fin s))

theorem Formalism.FourierDecayAlt.P.PBJ.Fub.xiE_apply (η : U.XiH (p + s) 0 (sigQ σh σb)) :
    xiE σh σb η = (((Matrix.of.symm (aN σh σb η.2.1), Matrix.of.symm (bN p s η.2.2)),
      (v1 σh σb η.2.1, u1 p s η.2.2)), ((Dx2.SL.uniqueT s).toInhabited.default, (v2 σh σb η.2.1, u2 p s η.2.2))) := by sorry

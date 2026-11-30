-- Prove2me | Theorems.hex_25.hex_b0.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_conj_split
-- name    : Formalism.FourierDecayAlt.P.PBJ.Fub.conj_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:09:40.353012+00:00
-- url     : https://prove2.me/theorems/25b0831c-bdc6-5e3b-999d-307d63c2248e
-- title:
--   Fub: conj split
-- statement:
--   The Fub construction uses the conj split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FubiniHeadLastPart.lean#L325-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FubiniHeadLastPart.lean#L325-L342

import Definitions.hex_5d.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostDensOfParts
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_2a.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCellsOfParts
import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Theorems.hex_9f.hex_85.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_conj_split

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

theorem Formalism.FourierDecayAlt.P.PBJ.Fub.conj_split (v : U.LW (sigQ σh σb) → ℂ) :
    U.wP (sigQ σh σb) * U.lowW (sigQ σh σb) v * (U.wP (sigQ σh σb))⁻¹ =
      U.blk2 1 0 (Matrix.of (Matrix.of.symm (aN σh σb v))) 1 *
        U.blk2 (U.wP σh * U.lowW σh (v1 σh σb v) * (U.wP σh)⁻¹) 0 0
          (U.wP σb * U.lowW σb (v2 σh σb v) * (U.wP σb)⁻¹) := by sorry

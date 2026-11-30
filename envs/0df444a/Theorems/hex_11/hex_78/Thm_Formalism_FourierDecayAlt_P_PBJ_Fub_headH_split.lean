-- Prove2me | Theorems.hex_11.hex_78.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_headH_split
-- name    : Formalism.FourierDecayAlt.P.PBJ.Fub.headH_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:09:30.969896+00:00
-- url     : https://prove2.me/theorems/117858a3-7ae0-5b66-bab9-2e8374319877
-- title:
--   Fub: head H split
-- statement:
--   The Fub construction uses the head H split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FubiniHeadLastPart.lean#L280-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FubiniHeadLastPart.lean#L280-L289

import Definitions.hex_5d.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostDensOfParts
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_2a.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCellsOfParts
import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Theorems.hex_80.hex_d7.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_headH_split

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
variable (σh : Equiv.Perm (Fin p)) (σb : Equiv.Perm (Fin s)) (dh : Fin p → ℂ) (db : Fin s → ℂ)

theorem Formalism.FourierDecayAlt.P.PBJ.Fub.headH_split (v : U.LW (sigQ σh σb) → ℂ) (u : G.UT (p + s) → ℂ) :
    U.headH (sigQ σh σb) (dQ dh db) v u =
      U.blk2 (U.wP σh * U.lowW σh (v1 σh σb v) * Matrix.diagonal dh * G.upper (u1 p s u))
        (U.wP σh * U.lowW σh (v1 σh σb v) * Matrix.diagonal dh * Bm p s u)
        (U.wP σb * Am σh σb v * Matrix.diagonal dh * G.upper (u1 p s u))
        (U.wP σb * Am σh σb v * Matrix.diagonal dh * Bm p s u +
          U.wP σb * U.lowW σb (v2 σh σb v) * Matrix.diagonal db * G.upper (u2 p s u)) := by sorry

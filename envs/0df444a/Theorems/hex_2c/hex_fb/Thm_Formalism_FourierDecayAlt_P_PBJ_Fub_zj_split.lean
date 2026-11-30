-- Prove2me | Theorems.hex_2c.hex_fb.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_zj_split
-- name    : Formalism.FourierDecayAlt.P.PBJ.Fub.zj_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:09:54.499797+00:00
-- url     : https://prove2.me/theorems/2cfbe2e5-b6bd-5019-bb35-1819d207924b
-- title:
--   Fub: zj split
-- statement:
--   The Fub construction uses the zj split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FubiniHeadLastPart.lean#L291-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FubiniHeadLastPart.lean#L291-L318

import Definitions.hex_5d.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostDensOfParts
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_2a.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCellsOfParts
import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Theorems.hex_d9.hex_48.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_zj_split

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

theorem Formalism.FourierDecayAlt.P.PBJ.Fub.zj_split (v : U.LW (sigQ σh σb) → ℂ) (u : G.UT (p + s) → ℂ) :
    U.headH (sigQ σh σb) (dQ dh db) v u =
      U.Zj (Matrix.of.symm (aN σh σb v)) (Matrix.of.symm (bN p s u)) (U.headH σh dh (v1 σh σb v) (u1 p s u))
        (U.headH σb db (v2 σh σb v) (u2 p s u)) := by sorry

-- Prove2me | Theorems.hex_48.hex_8c.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_muBlock_eq
-- name    : Formalism.FourierDecayAlt.P.PBJ.Om.muBlock_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:17:05.449986+00:00
-- url     : https://prove2.me/theorems/488c3004-cbc8-5903-8e7c-88e883c13e1b
-- title:
--   Om: mu Block eq
-- statement:
--   The Om construction uses the mu Block eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymmetricScalarBlockMatrixOneZero.lean#L275-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymmetricScalarBlockMatrixOneZero.lean#L275-L283

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod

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

theorem Formalism.FourierDecayAlt.P.PBJ.Om.muBlock_eq (β : ℂ) (n : ℕ) : G.muBlock β n =
    (Real.toNNReal (‖β‖ / (2 * Real.pi)) ^ (Fintype.card (Fin n) + (Fintype.card (G.UT n) + Fintype.card (Fin n)))) •
      ((volume : Measure (Fin n → ℂ)).prod ((volume : Measure (G.UT n → ℂ)).prod (volume : Measure (Fin n → ℂ)))) := by sorry

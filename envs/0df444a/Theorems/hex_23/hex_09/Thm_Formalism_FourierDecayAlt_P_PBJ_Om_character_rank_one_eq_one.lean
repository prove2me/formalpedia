-- Prove2me | Theorems.hex_23.hex_09.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_character_rank_one_eq_one
-- name    : Formalism.FourierDecayAlt.P.PBJ.Om.character_rank_one_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:18:03.718878+00:00
-- url     : https://prove2.me/theorems/230981b7-aea0-5d39-89c3-e2a4e5e442d0
-- title:
--   Om: character rank one eq one
-- statement:
--   The Om construction uses the character rank one eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymmetricScalarBlockMatrixOneZero.lean#L141-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymmetricScalarBlockMatrixOneZero.lean#L141-L147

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

theorem Formalism.FourierDecayAlt.P.PBJ.Om.character_rank_one_eq_one (β : ℂ) (y : U.XiH 1 0 (1 : Equiv.Perm (Fin 1))) : U.psiH β (1 : Equiv.Perm (Fin 1)) y = 1 := by sorry

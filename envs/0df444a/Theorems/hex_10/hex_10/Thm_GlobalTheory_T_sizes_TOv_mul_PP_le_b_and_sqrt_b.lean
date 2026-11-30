-- Prove2me | Theorems.hex_10.hex_10.Thm_GlobalTheory_T_sizes_TOv_mul_PP_le_b_and_sqrt_b
-- name    : GlobalTheory.T.sizes_TOv_mul_PP_le_b_and_sqrt_b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:49:47.374126+00:00
-- url     : https://prove2.me/theorems/1010bfcd-ba62-5aa0-9adf-72937b3e350c
-- title:
--   T: sizes TOv mul PP le b and sqrt b
-- statement:
--   The T construction uses the sizes TOv mul PP le b and sqrt b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowTOPPLeBStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowTOPPLeBStatement.lean#L7-L8

import Mathlib
import Definitions.hex_1b.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowTOPPLeB
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_a7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowTOPPLeBStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sizes_TOv_mul_PP_le_b_and_sqrt_b : SzRow (fun C D L => (((TOv L.sc : ℕ) : ℝ) * (C.T.CP * zBase L ^ C.T.eP) * L.sc.x ^ C.T.Cb ≤ L.sc.b) ∧ (((TOv L.sc : ℕ) : ℝ) * (C.T.CP * zBase L ^ C.T.eP) ≤ L.sc.b ^ (1 / 2 : ℝ)) ∧ ((C.T.CP * zBase L ^ C.T.eP) ^ 3 * ((TOv L.sc : ℕ) : ℝ) ^ 2 * L.sc.x ^ C.T.Cb ≤ L.sc.b) ∧ ((C.T.CP * zBase L ^ C.T.eP) ^ 3 * ((TOv L.sc : ℕ) : ℝ) ^ 2 ≤ L.sc.b ^ (1 / 2 : ℝ))) := by sorry

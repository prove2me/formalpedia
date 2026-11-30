-- Prove2me | Theorems.hex_2a.hex_c1.Thm_GlobalTheory_T_sizes_PP_pow_mul_dim_pow_div_le_TOv
-- name    : GlobalTheory.T.sizes_PP_pow_mul_dim_pow_div_le_TOv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:49:45.848228+00:00
-- url     : https://prove2.me/theorems/2ac17b36-b535-5ba2-8373-cefe5b3bea60
-- title:
--   T: sizes PP pow mul dim pow div le TOv
-- statement:
--   The T construction uses the sizes PP pow mul dim pow div le TOv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowTOLowerStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowTOLowerStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fd.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowTOLower
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_cb.hex_41.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowTOLowerStatement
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

theorem GlobalTheory.T.sizes_PP_pow_mul_dim_pow_div_le_TOv : SzRow (fun C D L => ((C.T.CP * zBase L ^ C.T.eP) ^ 4 * ((D.R.f * D.R.r.choose 2 : ℕ) : ℝ) ^ 3 * D.R.k * D.R.f * L.sc.x ^ C.T.Cp / ((D.R.m : ℝ) * L.de2) ≤ ((TOv L.sc : ℕ) : ℝ)) ∧ (((D.R.f * D.R.r.choose 2 : ℕ) : ℝ) * D.R.k / D.R.m ≤ ((TOv L.sc : ℕ) : ℝ))) := by sorry

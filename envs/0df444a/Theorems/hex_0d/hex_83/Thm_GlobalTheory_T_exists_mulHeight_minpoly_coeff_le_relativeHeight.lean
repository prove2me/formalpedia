-- Prove2me | Theorems.hex_0d.hex_83.Thm_GlobalTheory_T_exists_mulHeight_minpoly_coeff_le_relativeHeight
-- name    : GlobalTheory.T.exists_mulHeight_minpoly_coeff_le_relativeHeight
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:31:58.070429+00:00
-- url     : https://prove2.me/theorems/0d8376d9-dcef-5336-9439-7b8c6da70455
-- title:
--   T: exists mul Height minpoly coeff le relative Height
-- statement:
--   The T construction uses the exists mul Height minpoly coeff le relative Height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsMulHeightMinpolyCoeffLeRelativeHeightStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsMulHeightMinpolyCoeffLeRelativeHeightStatement.lean#L9-L10

import Mathlib
import Definitions.hex_d4.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMulHeightMinpolyCoeffLeRelativeHeight
import Mathlib
import Definitions.hex_01.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneLeHtE
import Definitions.hex_c7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMulHeightMinpolyCoeffLeRelativeHeightStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_mulHeight_minpoly_coeff_le_relativeHeight : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], ∃ (c : ℝ) (a : ℕ), ∀ (x : E) (j : ℕ), Height.mulHeight₁ ((minpoly F x).coeff j) ≤ c * (GlobalTheory.RatCount.htE F x : ℝ) ^ a := by sorry

-- Prove2me | Theorems.hex_12.hex_e8.Thm_GlobalTheory_ExpChartExpanding_norm_mul_le_left
-- name    : GlobalTheory.ExpChartExpanding.norm_mul_le_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:34:45.521089+00:00
-- url     : https://prove2.me/theorems/12e8d9bf-6765-5121-b158-0794c874699f
-- title:
--   Exp Chart Expanding: norm mul le left
-- statement:
--   The Exp Chart Expanding construction uses the norm mul le left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrderedProductExpExpandingRealSmul.lean#L55-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrderedProductExpExpandingRealSmul.lean#L55-L60

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.ExpChartExpanding
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
omit [NormedAlgebra ℝ A] [CompleteSpace A]

theorem GlobalTheory.ExpChartExpanding.norm_mul_le_left {x y : A} {a : ℝ} (hx : ‖x - 1‖ ≤ a - 1) : ‖x * y‖ ≤ a * ‖y‖ := by sorry

-- Prove2me | Theorems.hex_0c.hex_3f.Thm_GlobalTheory_ExpChartExpanding_norm_exp_smul_sub_one_le
-- name    : GlobalTheory.ExpChartExpanding.norm_exp_smul_sub_one_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:05:27.202468+00:00
-- url     : https://prove2.me/theorems/0c3fdbcb-9e68-40a3-becb-38270c3ce3cb
-- title:
--   Exp Chart Expanding: norm exp smul sub one le
-- statement:
--   The Exp Chart Expanding construction uses the norm exp smul sub one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrderedProductExpExpandingRealSmul.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrderedProductExpExpandingRealSmul.lean#L20-L26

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

theorem GlobalTheory.ExpChartExpanding.norm_exp_smul_sub_one_le {E : A} (hE : ‖E‖ ≤ 1) {s t : ℝ} (ht : t ∈ Set.Icc 0 s) :
    ‖NormedSpace.exp (t • E) - 1‖ ≤ Real.exp s - 1 := by sorry

-- Prove2me | Theorems.hex_26.hex_5b.Thm_GlobalTheory_ExpChartExpanding_sqrt_hs
-- name    : GlobalTheory.ExpChartExpanding.sqrt_hs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:10:42.459601+00:00
-- url     : https://prove2.me/theorems/265b9a56-643c-58dd-acdf-8cd97518f275
-- title:
--   Exp Chart Expanding: sqrt hs
-- statement:
--   The Exp Chart Expanding construction uses the sqrt hs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrderedProductExpExpandingRealSmul.lean#L172-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrderedProductExpExpandingRealSmul.lean#L172-L174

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
open scoped Matrix.Norms.Frobenius

theorem GlobalTheory.ExpChartExpanding.sqrt_hs {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) : Real.sqrt (hs g) = ‖g‖ := by sorry

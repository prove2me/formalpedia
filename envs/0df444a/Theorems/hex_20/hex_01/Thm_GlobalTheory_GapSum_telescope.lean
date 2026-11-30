-- Prove2me | Theorems.hex_20.hex_01.Thm_GlobalTheory_GapSum_telescope
-- name    : GlobalTheory.GapSum.telescope
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:48:17.378059+00:00
-- url     : https://prove2.me/theorems/20011977-4287-45f3-9ea9-4257a4662232
-- title:
--   Gap Sum: telescope
-- statement:
--   The Gap Sum construction uses the telescope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HsLeWeightedSumBlockVariancesOfGap.lean#L30-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HsLeWeightedSumBlockVariancesOfGap.lean#L30-L43

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_25.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HsLeWeightedSumBlockVariancesOfGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.GapSum

theorem GlobalTheory.GapSum.telescope (L : ℕ → ℝ) (m a b : ℕ) (ha : a ≤ m) :
    ∑ i ∈ range m, (if i + 1 ≤ a ∧ b < i + 1 then L i - L (i + 1) + 1 else 0) =
      if b < a then L b - L a + ((a : ℝ) - b) else 0 := by sorry

-- Prove2me | Theorems.hex_47.hex_e8.Thm_GlobalTheory_HarmRowDegree_sum_pad
-- name    : GlobalTheory.HarmRowDegree.sum_pad
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:46:00.355585+00:00
-- url     : https://prove2.me/theorems/47e8c463-376c-4ddd-b0b9-74e2c8413db5
-- title:
--   Harm Row Degree: sum pad
-- statement:
--   The Harm Row Degree construction uses the sum pad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SumRowDegreeEqOfHarmonicHighestCasimir.lean#L16-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SumRowDegreeEqOfHarmonicHighestCasimir.lean#L16-L32

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_f5.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumRowDegreeEqOfHarmonicHighestCasimir
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.HarmRowDegree
open GlobalTheory.Harm GlobalTheory.Harm.HighestUnique

theorem GlobalTheory.HarmRowDegree.sum_pad {n p : ℕ} (f : Fin p → ℤ) (hf : ∀ i : Fin p, n ≤ i → f i = 0) :
    ∑ k : Fin n, (if h : (k : ℕ) < p then f ⟨k, h⟩ else 0) = ∑ k, f k := by sorry

-- Prove2me | Theorems.hex_39.hex_2a.Thm_GlobalTheory_HarmRowDegree_casimir_value_pad
-- name    : GlobalTheory.HarmRowDegree.casimir_value_pad
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:56:45.079263+00:00
-- url     : https://prove2.me/theorems/392a054b-bbf2-5d93-9a80-bfbeeb7f5bea
-- title:
--   Harm Row Degree: casimir value pad
-- statement:
--   The Harm Row Degree construction uses the casimir value pad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SumRowDegreeEqOfHarmonicHighestCasimir.lean#L122-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SumRowDegreeEqOfHarmonicHighestCasimir.lean#L122-L132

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

theorem GlobalTheory.HarmRowDegree.casimir_value_pad {n p q : ℕ} (a : Fin p → ℕ) (b : Fin q → ℕ)
    (ha : ∀ i : Fin p, n ≤ i → a i = 0) (hb : ∀ i : Fin q, n ≤ i → b i = 0) :
    (∑ i : Fin p, (a i : ℤ) * (a i + p - 1 - 2 * (i : ℕ)) + ((n : ℤ) - p) * ∑ i, (a i : ℤ)) +
      (∑ i : Fin q, (b i : ℤ) * (b i + q - 1 - 2 * (i : ℕ)) + ((n : ℤ) - q) * ∑ i, (b i : ℤ)) =
    ∑ k : Fin n, mixedWeight n a b k * (mixedWeight n a b k + n - 1 - 2 * (k : ℕ)) +
      2 * ∑ k : Fin n, (if h : (k : ℕ) < p then (a ⟨k, h⟩ : ℤ) else 0) *
        (if h : n - 1 - (k : ℕ) < q then (b ⟨n - 1 - k, h⟩ : ℤ) else 0) := by sorry

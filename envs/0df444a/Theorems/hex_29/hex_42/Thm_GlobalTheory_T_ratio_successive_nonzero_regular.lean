-- Prove2me | Theorems.hex_29.hex_42.Thm_GlobalTheory_T_ratio_successive_nonzero_regular
-- name    : GlobalTheory.T.ratio_successive_nonzero_regular
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:33:17.156926+00:00
-- url     : https://prove2.me/theorems/2942cd0f-65ce-542d-bb82-88537f70bfd6
-- title:
--   T: ratio successive nonzero regular
-- statement:
--   The T construction uses the ratio successive nonzero regular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RatioSuccessiveNonzeroRegularStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RatioSuccessiveNonzeroRegularStatement.lean#L5-L6

import Mathlib
import Definitions.hex_8e.hex_96.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RatioSuccessiveNonzeroRegular
import Definitions.hex_ad.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RatioSuccessiveNonzeroRegularStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ratio_successive_nonzero_regular : ∀ (Φ : Type) [Field Φ] (R : Subring Φ) (N : ℕ) (G E : Fin N → Φ), (∀ i, E i ≠ 0) → (∀ i, (∏ k ∈ Finset.Iic i, G k) / E i ≠ 0 ∧ (∏ k ∈ Finset.Iic i, G k) / E i ∈ R ∧ ((∏ k ∈ Finset.Iic i, G k) / E i)⁻¹ ∈ R) → ∀ i : Fin N, G i / (if h : (i : ℕ) = 0 then E i else E i / E ⟨(i : ℕ) - 1, by have := i.2; omega⟩) ≠ 0 ∧ G i / (if h : (i : ℕ) = 0 then E i else E i / E ⟨(i : ℕ) - 1, by have := i.2; omega⟩) ∈ R ∧ (G i / (if h : (i : ℕ) = 0 then E i else E i / E ⟨(i : ℕ) - 1, by have := i.2; omega⟩))⁻¹ ∈ R := by sorry

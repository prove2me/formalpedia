-- Prove2me | Theorems.hex_29.hex_51.Thm_GlobalTheory_T_compact_adelic_integral_denominator
-- name    : GlobalTheory.T.compact_adelic_integral_denominator
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:26:24.841576+00:00
-- url     : https://prove2.me/theorems/29512713-a0b9-5bb9-8fc6-c3ab4a20739c
-- title:
--   T: compact adelic integral denominator
-- statement:
--   The T construction uses the compact adelic integral denominator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactAdelicIntegralDenominatorStatement.lean#L6-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactAdelicIntegralDenominatorStatement.lean#L6-L8

import Mathlib
import Definitions.hex_57.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactAdelicIntegralDenominator
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_40.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactAdelicIntegralDenominatorStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.compact_adelic_integral_denominator : ∀ (E : Type) [Field E] [NumberField E] (Q : Set (Af E)), IsCompact Q →
    ∃ D : ℕ, D ≠ 0 ∧ ∀ x : E, algebraMap E (Af E) x ∈ Q → ∃ r : 𝓞 E, (r : E) = D * x := by sorry

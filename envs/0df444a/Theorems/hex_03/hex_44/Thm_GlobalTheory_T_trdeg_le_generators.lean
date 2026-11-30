-- Prove2me | Theorems.hex_03.hex_44.Thm_GlobalTheory_T_trdeg_le_generators
-- name    : GlobalTheory.T.trdeg_le_generators
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:38:57.715625+00:00
-- url     : https://prove2.me/theorems/03442828-7814-44a0-b422-55210d7a8862
-- title:
--   T: trdeg le generators
-- statement:
--   The T construction uses the trdeg le generators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrdegLeGeneratorsStatement.lean#L5-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrdegLeGeneratorsStatement.lean#L5-L10

import Mathlib
import Definitions.hex_77.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrdegLeGenerators
import Mathlib
import Definitions.hex_47.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrdegLeGeneratorsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.trdeg_le_generators : ∀ {k K K' A : Type} [Field k] [Field K] [Field K'] [CommRing A] (ρ : k →+* K) (σ : K →+* K') (φ : A →+* K),
    Subfield.closure (Set.range φ) = ⊤ → ∀ (L₀ : Subfield K'),
    (∀ z ∈ L₀, @IsAlgebraic k K' _ _ (σ.comp ρ).toAlgebra z) → ∀ {d : ℕ} (cf : Fin d → K'),
    (∀ r, σ (φ r) ∈ Subfield.closure ((L₀ : Set K') ∪ Set.range cf)) →
    @Algebra.trdeg k K _ _ ρ.toAlgebra ≤ (d : Cardinal) := by sorry

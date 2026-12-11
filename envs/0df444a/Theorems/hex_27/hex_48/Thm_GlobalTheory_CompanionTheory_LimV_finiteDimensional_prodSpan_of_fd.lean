-- Prove2me | Theorems.hex_27.hex_48.Thm_GlobalTheory_CompanionTheory_LimV_finiteDimensional_prodSpan_of_fd
-- name    : GlobalTheory.CompanionTheory.LimV.finiteDimensional_prodSpan_of_fd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T16:59:30.202282+00:00
-- url     : https://prove2.me/theorems/2748390d-9452-5a51-bd24-48a70470c8ad
-- title:
--   Lim V: finite Dimensional prod Span of fd
-- statement:
--   The Lim V construction uses the finite Dimensional prod Span of fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimensionalProdSpan.lean#L9-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimensionalProdSpan.lean#L9-L24

import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
import Definitions.hex_c2.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalProdSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LimV

theorem GlobalTheory.CompanionTheory.LimV.finiteDimensional_prodSpan_of_fd : ∀ {A B : Type} (U₁ : Submodule ℂ (A → ℂ)) (U₂ : Submodule ℂ (B → ℂ)),
    FiniteDimensional ℂ U₁ → FiniteDimensional ℂ U₂ → FiniteDimensional ℂ (prodSpan U₁ U₂) := by sorry

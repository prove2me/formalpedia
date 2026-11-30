-- Prove2me | Theorems.hex_21.hex_84.Thm_GlobalTheory_CompanionTheory_TensorCompleteFinite_isAdicComplete_tensor_finite
-- name    : GlobalTheory.CompanionTheory.TensorCompleteFinite.isAdicComplete_tensor_finite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:52:38.381785+00:00
-- url     : https://prove2.me/theorems/2184e81d-3f0d-4002-8d9c-e8767e1e6688
-- title:
--   Tensor Complete Finite: is Adic Complete tensor finite
-- statement:
--   The Tensor Complete Finite construction uses the is Adic Complete tensor finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdicCompleteTensorFinite.lean#L47-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdicCompleteTensorFinite.lean#L47-L87

import Mathlib
import Definitions.hex_00.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsAdicCompleteOfPowSmulEqZero
import Definitions.hex_c4.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdicCompleteTensorFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensorCompleteFinite
open GlobalTheory.CompanionTheory.TensorComplete

theorem GlobalTheory.CompanionTheory.TensorCompleteFinite.isAdicComplete_tensor_finite : ∀ (W : Type) [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] (l : ℕ), Irreducible (l : W) →
    ∀ (A : Type) [CommRing A] [Algebra W A] [IsAdicComplete (Ideal.span {(l : A)}) A]
      (L : Type 1) [AddCommGroup L] [Module W L] [Module.Finite W L],
      IsAdicComplete (Ideal.span {(l : A)}) (A ⊗[W] L) := by sorry

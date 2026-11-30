-- Prove2me | Theorems.hex_01.hex_3b.Thm_GlobalTheory_CompanionTheory_FriedrichsFc_exists_extension
-- name    : GlobalTheory.CompanionTheory.FriedrichsFc.exists_extension
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:58:45.34113+00:00
-- url     : https://prove2.me/theorems/013bb9ff-d70e-519f-be8c-8e16a33b6876
-- title:
--   Friedrichs Fc: exists extension
-- statement:
--   The Friedrichs Fc construction uses the exists extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FriedrichsExtensionFacts.lean#L10-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FriedrichsExtensionFacts.lean#L10-L25

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_99.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FriedrichsExtensionFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FriedrichsFc
open UniformSpace (Completion)

theorem GlobalTheory.CompanionTheory.FriedrichsFc.exists_extension {E F : Type} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (f : E →ₗ[ℂ] F) (hf : ∀ u, ‖f u‖ ≤ ‖u‖) :
    ∃ g : Completion E →L[ℂ] F, (∀ u : E, g (u : Completion E) = f u) ∧ ‖g‖ ≤ 1 := by sorry

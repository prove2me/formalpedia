-- Prove2me | Theorems.hex_3d.hex_35.Thm_GlobalTheory_CompanionTheory_InterpLoc_bound_of_injective
-- name    : GlobalTheory.CompanionTheory.InterpLoc.bound_of_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:57:48.067008+00:00
-- url     : https://prove2.me/theorems/3d356ca1-6806-5145-baab-ba764ec20bf0
-- title:
--   Interp Loc: bound of injective
-- statement:
--   The Interp Loc construction uses the bound of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InterpolationLocalL2Bound.lean#L38-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InterpolationLocalL2Bound.lean#L38-L78

import Mathlib
import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_5e.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterpolationLocalL2Bound
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InterpLoc

theorem GlobalTheory.CompanionTheory.InterpLoc.bound_of_injective {Y : Type} [MeasurableSpace Y] (μ : Measure Y)
    (Ψ : Submodule ℂ (Y → ℂ)) [FiniteDimensional ℂ Ψ]
    (hm : ∀ ψ ∈ Ψ, MemLp ψ 2 μ) (hinj : ∀ ψ ∈ Ψ, ψ =ᵐ[μ] 0 → ψ = 0) (y₀ : Y) :
    ∃ C : NNReal, ∀ ψ ∈ Ψ, ‖ψ y₀‖ₑ ^ 2 ≤ C * ∫⁻ y, ‖ψ y‖ₑ ^ 2 ∂μ := by sorry

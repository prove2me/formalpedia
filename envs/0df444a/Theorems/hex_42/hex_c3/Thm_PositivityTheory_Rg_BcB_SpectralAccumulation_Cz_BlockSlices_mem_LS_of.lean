-- Prove2me | Theorems.hex_42.hex_c3.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_BlockSlices_mem_LS_of
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockSlices.mem_LS_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:27:29.929696+00:00
-- url     : https://prove2.me/theorems/42c3a03b-711c-5fd6-b26c-197afcb1554f
-- title:
--   Block Slices: mem LS of
-- statement:
--   The Block Slices construction uses the mem LS of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/ActFinApply.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/ActFinApply.lean#L37-L39

import Definitions.hex_d3.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PBlocksSl
import Definitions.hex_1a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetDiagonalBlockActsByInfinitesimalCharac
import Definitions.hex_e4.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliLeviFactorizationSum
import Definitions.hex_f9.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementB
import Definitions.hex_e8.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFiniteFormsGLSingleCharSpanMem
import Definitions.hex_51.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericFiniteByInduction
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_d5.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_ActFinApply
import Theorems.hex_13.hex_42.Thm_GlobalTheory_GKExtLevel_lev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Affgl PositivityTheory.Rg.Rs GlobalTheory.BlockCap
open PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockDerivatives
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockSlices
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {r s : ℕ}

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockSlices.mem_LS_of {U : Submodule ℂ (Sm E (r + s))} {T : Sm E (r + s) →ₗ[ℂ] Sm E (r + s)} {ψ : Sm E (r + s)}
    (hψ : ψ ∈ U) (ℓ : Sm E r) (m₂ : GA E s) (h : ∀ m₁, ℓ.1 m₁ = (T ψ).1 (lev (Ad E) r s (m₁, m₂))) : ℓ ∈ LS U T := by sorry

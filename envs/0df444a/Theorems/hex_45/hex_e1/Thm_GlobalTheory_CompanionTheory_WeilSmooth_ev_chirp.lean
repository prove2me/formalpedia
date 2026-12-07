-- Prove2me | Theorems.hex_45.hex_e1.Thm_GlobalTheory_CompanionTheory_WeilSmooth_ev_chirp
-- name    : GlobalTheory.CompanionTheory.WeilSmooth.ev_chirp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:35:39.540751+00:00
-- url     : https://prove2.me/theorems/45e1fcb1-9fb6-5f3b-9aed-af7dd682e5b6
-- title:
--   Weil Smooth: ev chirp
-- statement:
--   The Weil Smooth construction uses the ev chirp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilSmoothnessHypothesis.lean#L159-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilSmoothnessHypothesis.lean#L159-L171

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Definitions.hex_01.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RWConstMul
import Definitions.hex_22.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilInducedRepresentationHypothesisStatement
import Definitions.hex_47.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationHypothesisStatement
import Definitions.hex_8b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenKerOfContinuous
import Definitions.hex_74.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilSmoothnessHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel Topology
open Filter
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSmooth
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type} [Field E] [Algebra F E] [TopologicalSpace E]

theorem GlobalTheory.CompanionTheory.WeilSmooth.ev_chirp {χ : AddChar F Circle} (hlc : IsLocallyConstant fun x => (χ x : ℂ))
    (hN : Continuous (Algebra.norm F : E → F)) {Ψ : E → ℂ} (hΨ : HasCompactSupport Ψ) :
    ∀ᶠ b in 𝓝 (0 : F), ∀ z, (χ (b * Algebra.norm F z) : ℂ) * Ψ z = Ψ z := by sorry

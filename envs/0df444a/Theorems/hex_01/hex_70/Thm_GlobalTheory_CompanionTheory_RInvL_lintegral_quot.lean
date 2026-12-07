-- Prove2me | Theorems.hex_01.hex_70.Thm_GlobalTheory_CompanionTheory_RInvL_lintegral_quot
-- name    : GlobalTheory.CompanionTheory.RInvL.lintegral_quot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:55:08.450534+00:00
-- url     : https://prove2.me/theorems/0170ae30-6e17-598c-aa1d-b82c4cb7a46a
-- title:
--   RInv L: lintegral quot
-- statement:
--   The RInv L construction uses the lintegral quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaIntegralRightTranslateInvariant.lean#L93-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaIntegralRightTranslateInvariant.lean#L93-L109

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
import Definitions.hex_19.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaIntegralRightTranslateInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GJTwo
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RInvL
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RInvL.lintegral_quot (ψ : AddChar F Circle) {c : ENNReal}
    (hc : ∀ f : GL (Fin 2) F → ENNReal, Measurable f →
      ∫⁻ p, ∫⁻ x, ENNReal.ofReal (wR p) * f (uni2 x * hI p) ∂selfDualMeasure ψ ∂mIw ψ =
        c * ∫⁻ g, f g ∂LFS.hG ψ)
    {f φ : GL (Fin 2) F → ENNReal} (hf : Measurable f) (hN : ∀ x h, f (uni2 x * h) = f h)
    (hφ : Measurable φ) (h1 : ∀ h, ∫⁻ x, φ (uni2 x * h) ∂selfDualMeasure ψ = 1) :
    ∫⁻ p, ENNReal.ofReal (wR p) * f (hI p) ∂mIw ψ = c * ∫⁻ g, f g * φ g ∂LFS.hG ψ := by sorry

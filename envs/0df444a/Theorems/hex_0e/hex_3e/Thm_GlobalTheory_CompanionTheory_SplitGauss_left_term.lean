-- Prove2me | Theorems.hex_0e.hex_3e.Thm_GlobalTheory_CompanionTheory_SplitGauss_left_term
-- name    : GlobalTheory.CompanionTheory.SplitGauss.left_term
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:05:24.94504+00:00
-- url     : https://prove2.me/theorems/0e3e1dc2-7fe1-5740-a967-cf7666635d55
-- title:
--   Split Gauss: left term
-- statement:
--   The Split Gauss construction uses the left term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableCharMul.lean#L57-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableCharMul.lean#L57-L83

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_1f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureTensorDecompositionLocal
import Definitions.hex_d0.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableCharMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitGauss
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.SplitGauss.left_term {χ : AddChar F Circle} (hχ : Continuous χ) (hχ1 : χ ≠ 1) (a : F) {f g : F → ℂ}
    (hf : f ∈ schwartzBruhat F) (hg : g ∈ schwartzBruhat F) :
    Integrable (fun u : F × F => (χ (a * (u.1 * u.2)) : ℂ) *
      (localFourier (selfDualMeasure χ) χ f u.2 * localFourier (selfDualMeasure χ) χ g u.1)) (muS χ) ∧
    ∫ u : F × F, (χ (a * (u.1 * u.2)) : ℂ) *
      (localFourier (selfDualMeasure χ) χ f u.2 * localFourier (selfDualMeasure χ) χ g u.1) ∂muS χ =
      ∫ x, localFourier (selfDualMeasure χ) χ g x * f (-(a * x)) ∂selfDualMeasure χ := by sorry

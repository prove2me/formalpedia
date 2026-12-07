-- Prove2me | Theorems.hex_07.hex_df.Thm_GlobalTheory_CompanionTheory_SplitGauss_subst_term
-- name    : GlobalTheory.CompanionTheory.SplitGauss.subst_term
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:05:29.806408+00:00
-- url     : https://prove2.me/theorems/07df4437-403d-56cc-8141-504949436e70
-- title:
--   Split Gauss: subst term
-- statement:
--   The Split Gauss construction uses the subst term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableCharMul.lean#L108-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableCharMul.lean#L108-L119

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

theorem GlobalTheory.CompanionTheory.SplitGauss.subst_term (χ : AddChar F Circle) {a : F} (ha : a ≠ 0) (f g : F → ℂ) :
    ∫ x, localFourier (selfDualMeasure χ) χ g x * f (-(a * x)) ∂selfDualMeasure χ =
      (((modulus a : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ x, f x * localFourier (selfDualMeasure χ) χ g (-x / a) ∂selfDualMeasure χ := by sorry

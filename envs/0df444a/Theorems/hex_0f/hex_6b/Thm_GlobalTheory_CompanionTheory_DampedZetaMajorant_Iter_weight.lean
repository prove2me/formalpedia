-- Prove2me | Theorems.hex_0f.hex_6b.Thm_GlobalTheory_CompanionTheory_DampedZetaMajorant_Iter_weight
-- name    : GlobalTheory.CompanionTheory.DampedZetaMajorant.Iter.weight
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:53:52.161188+00:00
-- url     : https://prove2.me/theorems/0f6b216a-8b52-522d-bbb6-01f784cd7991
-- title:
--   Iter: weight
-- statement:
--   The Iter construction uses the weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZetaIntegrandEqIteratedIntegral.lean#L95-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZetaIntegrandEqIteratedIntegral.lean#L95-L109

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_5f.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegrandEqIteratedIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.DampedZetaMajorant.Iter
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.DampedZetaMajorant.Iter.weight (p : Fˣ × Fˣ × GL (Fin 2) F) (hp : p.2.2 ∈ K2 F) (t : Fˣ) (s : ℂ) :
    ((wR p : ℝ) : ℂ) * mp (t * GeneralLinearGroup.det (hI p)) (s + 1 / 2) * mp t⁻¹ (s - 1 / 2) =
      mp (GeneralLinearGroup.det (hI p)) (1 / 2) * mp t 1 * mp p.1 (s - 1) * mp p.2.1 (2 * s) := by sorry

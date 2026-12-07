-- Prove2me | Theorems.hex_0a.hex_ff.Thm_GlobalTheory_CompanionTheory_PureTensor_schwartzBruhat_pure_tensor_sum
-- name    : GlobalTheory.CompanionTheory.PureTensor.schwartzBruhat_pure_tensor_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:35:48.804896+00:00
-- url     : https://prove2.me/theorems/0aff6b9c-3969-551c-a4b9-04f166675787
-- title:
--   Pure Tensor: schwartz Bruhat pure tensor sum
-- statement:
--   The Pure Tensor construction uses the schwartz Bruhat pure tensor sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PureTensorDecompositionLocal.lean#L179-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PureTensorDecompositionLocal.lean#L179-L186

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_1f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureTensorDecompositionLocal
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PureTensor
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.PureTensor.schwartzBruhat_pure_tensor_sum (Φ : Matrix (Fin 2) (Fin 3) F → ℂ) (h : IsLocallyConstant Φ)
    (hc : HasCompactSupport Φ) :
    ∃ (n : ℕ) (f : Fin n → Matrix (Fin 2) (Fin 2) F → ℂ) (g : Fin n → (Fin 2 → F) → ℂ),
      (∀ i, SB2 (f i)) ∧ (∀ i, IsLocallyConstant (g i) ∧ HasCompactSupport (g i)) ∧
      ∀ A y, Φ (cat3 A y) = ∑ i, f i A * g i y := by sorry

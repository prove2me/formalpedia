-- Prove2me | Theorems.hex_02.hex_84.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Slice_integrable_J
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Slice.integrable_J
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:50:53.950692+00:00
-- url     : https://prove2.me/theorems/0284d881-27f9-547c-87db-8b49d63e22fc
-- title:
--   Slice: integrable J
-- statement:
--   The Slice construction uses the integrable J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftPartialFourierTwistedIntegral.lean#L35-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftPartialFourierTwistedIntegral.lean#L35-L48

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_5e.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftPartialFourierTwistedIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Slice
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Slice.integrable_J {ψ : AddChar F Circle} (hψ : Continuous ψ) {p : Matrix (Fin 2) (Fin 2) F → ℂ} (hp : SB2 p) :
    Integrable (J ψ p) ((selfDualMeasure ψ).prod ((selfDualMeasure ψ).prod (selfDualMeasure ψ))) := by sorry

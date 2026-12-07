-- Prove2me | Theorems.hex_21.hex_98.Thm_GlobalTheory_CompanionTheory_RSPlane_plane_fourier_sum
-- name    : GlobalTheory.CompanionTheory.RSPlane.plane_fourier_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:22.124852+00:00
-- url     : https://prove2.me/theorems/219849b1-4848-583d-a152-370db543010d
-- title:
--   RSPlane: plane fourier sum
-- statement:
--   The RSPlane construction uses the plane fourier sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergSeventhOfSecond.lean#L152-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergSeventhOfSecond.lean#L152-L167

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_29.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerPureTensorFormula
import Definitions.hex_c5.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLocalTateIntegral
import Definitions.hex_71.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergSeventhOfSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.R Ad3.SchwartzSpaceL2
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSPlane
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RSPlane.plane_fourier_sum {ψ : AddChar F Circle} (hψ : Continuous ψ) {n : ℕ} {a b : Fin n → F → ℂ}
    (ha : ∀ i, a i ∈ schwartzBruhat F) (hb : ∀ i, b i ∈ schwartzBruhat F) (r : Fin 2 → F) :
    ∫ r', (∑ i, SchwartzSpaceL2.pt (a i) (b i)) r' * (ψ (r' 0 * r 0 + r' 1 * r 1) : ℂ) ∂m2 ψ =
      ∑ i, localFourier (selfDualMeasure ψ) ψ (a i) (r 0) *
        localFourier (selfDualMeasure ψ) ψ (b i) (r 1) := by sorry

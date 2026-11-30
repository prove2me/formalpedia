-- Prove2me | Theorems.hex_3f.hex_7f.Thm_MarkovScattering_ChargedSpectrum_Sites_physical_data_determine_connected
-- name    : MarkovScattering.ChargedSpectrum.Sites.physical_data_determine_connected
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:57:20.187154+00:00
-- url     : https://prove2.me/theorems/3f7ffd3a-409a-5483-b131-d583aa1a0b53
-- title:
--   Shared-site rigidity propagates to all connected finite-order coefficients
-- statement:
--   Given equal labelled masses and signed four-leg arrays, nonnegative masses and positive scale, and weighted-dual frame identities, one permutation identifies the hidden kernels, weights, and all connected coefficients with common finite regulators and arbitrary modal sources.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ChargedSpectrumConnected.lean#L308-L333

import Definitions.hex_25.hex_f8.Def_MarkovScatteringCharged_ChargedSpectrumConnected

open MarkovScattering MarkovScattering.ChargedSpectrum.Sites
open MarkovScattering.ChargedSpectrum.Perturbation
open Matrix
noncomputable section
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable {P Q : Matrix A A ℂ}

theorem MarkovScattering.ChargedSpectrum.Sites.physical_data_determine_connected (F : Frame P) (H : Frame Q) (offset scale : ℝ)
    (hs : 0 < scale) (hpos : ∀ a, 0 ≤ F.mass offset scale a)
    (mass : F.mass offset scale = H.mass offset scale)
    (readings : F.physicalRead offset scale = H.physicalRead offset scale)
    (π ρ : A → ℝ) (hF : ∀ a x, F.analyze a x = star (F.synth x a)*(π x : ℂ))
    (hH : ∀ a x, H.analyze a x = star (H.synth x a)*(ρ x : ℂ)) :
    ∃ E : A ≃ A, (∀ x y, Q x y = P (E x) (E y)) ∧ (∀ x, ρ x = π (E x)) ∧
      ∀ (n v : ℕ) (T : Matrix B B ℂ) (source : Fin n → B → A → ℂ),
        connectedCoefficient n v T Q ρ offset scale (H.siteSource source) =
          connectedCoefficient n v T P π offset scale (F.siteSource source) := by sorry

-- Prove2me | solution 1 for MarkovScattering.ChargedSpectrum.Sites.physical_on_shell_data_determine_connected
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:58:45.179308+00:00
-- url     : https://prove2.me/submissions/e2c668df-60d6-431d-8a9a-f31ce8ae0861

import Theorems.hex_3f.hex_7f.Thm_MarkovScattering_ChargedSpectrum_Sites_physical_data_determine_connected
import Definitions.hex_25.hex_f8.Def_MarkovScatteringCharged_ChargedSpectrumConnected

open MarkovScattering MarkovScattering.ChargedSpectrum.Sites
open MarkovScattering.ChargedSpectrum.Perturbation
open Matrix
noncomputable section
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable {P Q : Matrix A A ℂ}

theorem solution (F : Frame P) (H : Frame Q)
    (offset scale : ℝ) (hmid : 0 ≤ offset) (hs : 0 < scale)
    (hpos : ∀ a, 0 ≤ F.mass offset scale a)
    (mass : F.mass offset scale = H.mass offset scale)
    (readings : F.physicalRead offset scale = H.physicalRead offset scale)
    (π ρ : A → ℝ) (hF : ∀ a x, F.analyze a x = star (F.synth x a)*(π x : ℂ))
    (hH : ∀ a x, H.analyze a x = star (H.synth x a)*(ρ x : ℂ)) :
    let μ := F.mass offset scale
    let s := commonPhysicalEnergy μ offset
    (∀ a b c, PhysicalProbe (μ b) offset (μ c) (μ a) s (-s/2)) ∧
      ∃ E : A ≃ A, (∀ x y, Q x y = P (E x) (E y)) ∧ (∀ x, ρ x = π (E x)) ∧
        ∀ (n v : ℕ) (T : Matrix B B ℂ) (source : Fin n → B → A → ℂ),
          connectedCoefficient n v T Q ρ offset scale (H.siteSource source) =
            connectedCoefficient n v T P π offset scale (F.siteSource source) := by
  exact ⟨fun a b c => (F.physical_neutral_probe offset scale hmid hpos a b c).1,
    physical_data_determine_connected F H offset scale hs hpos mass readings π ρ hF hH⟩

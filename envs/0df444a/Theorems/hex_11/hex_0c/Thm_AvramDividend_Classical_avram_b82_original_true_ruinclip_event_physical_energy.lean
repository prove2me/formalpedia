-- Prove2me | Theorems.hex_11.hex_0c.Thm_AvramDividend_Classical_avram_b82_original_true_ruinclip_event_physical_energy
-- name    : AvramDividend.Classical.avram_b82_original_true_ruinclip_event_physical_energy
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-13T22:42:36.536893+00:00
-- url     : https://prove2.me/theorems/110c3a38-0d17-4d5f-9085-0fcb6964f41e
-- title:
--   Original true ruin-clipped finite-mixed physical stopped source energy on measurable positive-clock event
-- statement:
--   Actual ORIGINAL finite-cap ruin-clipped positive-clock physical source expected energy on a measurable GOOD EVENT, avoiding vacuous global strict-interior assumptions when some sample paths have zero clock. For every fixed grid index selected inside the clock on the GOOD EVENT, B80 supplies the true original pre-ruin and pre-upcrossing compact source bounds; B81 provides the event-restricted mixed source-square-energy. Actual global stopping-time endpoints give source and duration measurability by B74, and the genuine global horizon bound gives duration integrability by B70. The event may discard zero-clock paths and the one final ruin-crossing cell. The original negative-jump count domination and physically valid no-contact Gaussian source split/energy are still explicit assumptions; terminal original nonlinear generator killing and cash Stieltjes ledger remain separate. No post-ruin cash, invented Gaussian independence or global negative-jump second moment.
-- source:
--   Avram Palmowski Pistorius (2007) Proposition 4(i), source B80/B81/B74/B70 original physical hypotheses.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_a1.hex_51.Def_AvramDividend_Classical_TwoSidedExit
import Theorems.hex_0b.hex_f8.Thm_AvramDividend_Classical_avram_b60_original_compact_jumpless_gaussian_jumpcell_square_split
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_58.hex_66.Thm_AvramDividend_Classical_avram_b61_original_compact_mixed_source_uniform_expected_square_energy
import Theorems.hex_73.hex_12.Thm_AvramDividend_Classical_avram_b81_original_event_restricted_preexit_mixed_energy
import Theorems.hex_33.hex_cf.Thm_AvramDividend_Classical_avram_b80_original_true_ruinclip_event_interior_source_envelope
import Theorems.hex_19.hex_88.Thm_AvramDividend_Classical_avram_b70_original_bounded_physical_duration_square_energy_integrable
import Theorems.hex_28.hex_d6.Thm_AvramDividend_Classical_avram_b74_original_true_stopping_grid_mixed_source_duration_measurable
open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal BigOperators
noncomputable section

theorem AvramDividend.Classical.avram_b82_original_true_ruinclip_event_physical_energy
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hFinite : X.ν (Iio (0 : ℝ)) ≠ ⊤)
    (x : ℝ) (hx : 0 < x) (C : ℝ≥0∞)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (n : ℕ) (ρ : Ω → ℝ≥0)
    (hρbound : ∀ ω, ρ ω ≤ (n : ℝ≥0))
    (hρclip : ∀ ω, ρ ω ≤
      (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal)
    (κ : ℕ → Ω → ℝ≥0)
    (hκexact : ∀ k ω, κ k ω =
      (min (ρ ω : ℝ≥0∞)
        (twoSidedExitUpTime X ((k : ℝ) + 1) ω)).toNNReal)
    (k : ℕ) (A : Set Ω) (hA : MeasurableSet A)
    (S : Finset ℕ) (s t : ℕ → Ω → ℝ≥0)
    (V : ℕ → Ω → ℝ) (J : Ω → Finset ℕ)
    (d : ℝ)
    (hInterior : ∀ ω ∈ A, ∀ i ∈ S,
      s i ω ≤ t i ω ∧
      (t i ω : ℝ≥0∞) < (κ k ω : ℝ≥0∞))
    (hJsub : ∀ ω, J ω ⊆ S)
    (hJmeas : Measurable (fun ω : Ω => ((J ω).card : ℝ)))
    (hJdom : ∀ ω : Ω, ((J ω).card : ℝ) ≤
      (((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc 0 (n : ℝ≥0) ×ˢ Iio (0 : ℝ))).toReal)
    (hNoJump : ∀ ω ∈ A, ∀ i ∈ S, i ∉ J ω →
      X.X (t i ω) ω - X.X (s i ω) ω -
        ((t i ω - s i ω : ℝ≥0) : ℝ) * X.c =
          V i ω + d * ((t i ω - s i ω : ℝ≥0) : ℝ))
    (hOrder : ∀ ω i, i ∈ S → s i ω ≤ t i ω)
    (hTglobal : ∀ ω i, i ∈ S → t i ω ≤ (n : ℝ≥0))
    (hsStop : ∀ i ∈ S, IsStoppingTime 𝓕.rightCont
      (fun ω => (s i ω : WithTop ℝ≥0)))
    (htStop : ∀ i ∈ S, IsStoppingTime 𝓕.rightCont
      (fun ω => (t i ω : WithTop ℝ≥0)))
    (hGI : Integrable (fun ω => ∑ i ∈ S, (V i ω)^2) P) :
    let E : Ω → ℝ := fun ω =>
      ∑ i ∈ S, (X.X (t i ω) ω - X.X (s i ω) ω -
        ((t i ω - s i ω : ℝ≥0) : ℝ) * X.c)^2
    let G : Ω → ℝ := fun ω => ∑ i ∈ S, (V i ω)^2
    let D : Ω → ℝ := fun ω =>
      ∑ i ∈ S, (((t i ω - s i ω : ℝ≥0) : ℝ))^2
    IntegrableOn E A P ∧ (∫ ω in A, E ω ∂P) ≤
      2 * (∫ ω in A, G ω ∂P) + 2 * d^2 * (∫ ω in A, D ω ∂P) +
        (x + ((k : ℝ) + 1) + ((n : ℝ≥0) : ℝ) * |X.c|)^2 * (((n : ℝ≥0) : ℝ≥0∞) * X.ν (Iio (0 : ℝ))).toReal := by sorry

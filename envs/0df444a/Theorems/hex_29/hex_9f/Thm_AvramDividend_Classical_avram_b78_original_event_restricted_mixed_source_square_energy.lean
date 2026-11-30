-- Prove2me | Theorems.hex_29.hex_9f.Thm_AvramDividend_Classical_avram_b78_original_event_restricted_mixed_source_square_energy
-- name    : AvramDividend.Classical.avram_b78_original_event_restricted_mixed_source_square_energy
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-13T13:01:01.875541+00:00
-- url     : https://prove2.me/theorems/299fa6d8-ebdb-487f-b81b-e9f378e6126c
-- title:
--   Original mixed finite-activity source mesh expected square energy restricted to physical good event
-- statement:
--   Original finite-activity mixed Levy source square-energy estimate restricted to an arbitrary measurable good event. Actual selected-cell assumptions (no-mark Gaussian and drift split, and compact source increment for original negative-mark cells) are required ONLY on the selected event. That event can exclude zero stopping-clock paths and the terminal ruin-contact cell. Source hJdom remains controlled by the actual negative-jump count and global Gaussian/elapsed-square integrability are explicit. Apply Proved B60 pathwise split on the event, Proved B58 original expected count on the same event, and event-restricted integral comparison. Addresses the global fixed-index strict-interior quantifier flaw of B73/B75. This is a conditional energy theorem and does not yet prove the physical event hypotheses or full signed cash ledger.
-- source:
--   Avram Palmowski Pistorius 2007 Proposition 4(i); Proved original B60/B58, pinned Mathlib event-restricted integrals.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_0b.hex_f8.Thm_AvramDividend_Classical_avram_b60_original_compact_jumpless_gaussian_jumpcell_square_split
import Theorems.hex_f3.hex_db.Thm_AvramDividend_Classical_avram_b58_original_selected_negative_jump_cells_uniform_count_L1
open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal BigOperators
noncomputable section

theorem AvramDividend.Classical.avram_b78_original_event_restricted_mixed_source_square_energy
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hFinite : X.ν (Iio (0 : ℝ)) ≠ ⊤)
    (A : Set Ω) (hA : MeasurableSet A)
    (T : ℝ≥0) (S : Finset ℕ) (s t : ℕ → Ω → ℝ≥0)
    (V : ℕ → Ω → ℝ) (J : Ω → Finset ℕ)
    (d a b : ℝ) (hab : a ≤ b)
    (hJsub : ∀ ω, J ω ⊆ S)
    (hJmeas : Measurable (fun ω : Ω => ((J ω).card : ℝ)))
    (hJdom : ∀ ω : Ω, ((J ω).card : ℝ) ≤
      (((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc 0 T ×ˢ Iio (0 : ℝ))).toReal)
    (hNoJump : ∀ ω ∈ A, ∀ i ∈ S, i ∉ J ω →
      X.X (t i ω) ω - X.X (s i ω) ω -
        ((t i ω - s i ω : ℝ≥0) : ℝ) * X.c =
          V i ω + d * ((t i ω - s i ω : ℝ≥0) : ℝ))
    (hJump : ∀ ω ∈ A, ∀ i ∈ S, i ∈ J ω →
      |X.X (t i ω) ω - X.X (s i ω) ω -
        ((t i ω - s i ω : ℝ≥0) : ℝ) * X.c| ≤ b - a)
    (hEmeas : Measurable (fun ω =>
      ∑ i ∈ S, (X.X (t i ω) ω - X.X (s i ω) ω -
        ((t i ω - s i ω : ℝ≥0) : ℝ) * X.c)^2))
    (hGI : Integrable (fun ω => ∑ i ∈ S, (V i ω)^2) P)
    (hDI : Integrable (fun ω => ∑ i ∈ S,
      (((t i ω - s i ω : ℝ≥0) : ℝ))^2) P) :
    let E : Ω → ℝ := fun ω =>
      ∑ i ∈ S, (X.X (t i ω) ω - X.X (s i ω) ω -
        ((t i ω - s i ω : ℝ≥0) : ℝ) * X.c)^2
    let G : Ω → ℝ := fun ω => ∑ i ∈ S, (V i ω)^2
    let D : Ω → ℝ := fun ω =>
      ∑ i ∈ S, (((t i ω - s i ω : ℝ≥0) : ℝ))^2
    IntegrableOn E A P ∧ (∫ ω in A, E ω ∂P) ≤
      2 * (∫ ω in A, G ω ∂P) + 2 * d^2 * (∫ ω in A, D ω ∂P) +
        (b-a)^2 * ((T : ℝ≥0∞) * X.ν (Iio (0 : ℝ))).toReal := by sorry

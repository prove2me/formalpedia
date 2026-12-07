-- Prove2me | Theorems.hex_27.hex_07.Thm_Kyprianou_Ch10_LampertiRepair_avram_strong_markov_at_capped_extended_clock
-- name    : Kyprianou.Ch10.LampertiRepair.avram_strong_markov_at_capped_extended_clock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T12:12:14.859038+00:00
-- url     : https://prove2.me/theorems/2707149b-b4e5-5f78-af2e-d657a4222ccd
-- title:
--   The original driver has its full strong Markov path law on bounded inverse-clock slices
-- statement:
--   Cap the extended stopping time, and slice its actual stopped-history event by the cap to apply strong Markov with the unchanged future law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

theorem Kyprianou.Ch10.LampertiRepair.avram_strong_markov_at_capped_extended_clock
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} (L : SpectrallyNegativeLevy P F)
    (θ : Ω → ℝ≥0∞) (hθ : IsStoppingTime F θ)
    (A : Set Ω) (hA : ∀ r : ℝ≥0, MeasurableSet[F r] (A ∩ {w | θ w ≤ (r : ℝ≥0∞)}))
    (n : ℝ≥0) :
    let τ := fun w => (min (θ w) (n : ℝ≥0∞)).toNNReal
    let B := A ∩ {w | θ w ≤ (n : ℝ≥0∞)}
    P.map (fun w => (B.indicator (fun _ : Ω => (1 : ℝ)) w,
       fun t : ℝ≥0 => L.X (τ w + t) w - L.X (τ w) w)) =
       (P.map (B.indicator (fun _ : Ω => (1 : ℝ)))).prod
         (P.map (fun w t => L.X t w)) := by sorry

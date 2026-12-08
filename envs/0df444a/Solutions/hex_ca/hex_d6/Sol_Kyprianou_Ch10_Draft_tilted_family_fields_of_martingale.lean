-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.tilted_family_fields_of_martingale
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T04:52:10.522298+00:00
-- url     : https://prove2.me/submissions/71006657-118a-491a-9949-1e9d3f870ee7

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_4b.hex_2c.Thm_Kyprianou_Ch10_Grey_finite_horizon_size_biased_laws_compatible
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
import Theorems.hex_4a.hex_f0.Thm_Kyprianou_Ch10_Draft_tilted_mass_one_of_martingale
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity)

/-- The import-route content of the tilted family, minus the global law
(Round 21, Lane 3, helper H3).

Given the filtration and martingale clause handed over by `result_10_12_v2`
(82b57164), the tilted family `Q t = (Y.law x).withDensity (populationDensity
Y ρ x t)` has mass one at each time (H2, via the 025b6553 derivation), the
finite-time density identity (withDensity + `population_natural_past`
5a3a6685), and martingale consistency (4b2c2e4e). The global `law` field of
`TiltedFamily` is NOT here — it needs the Kolmogorov L2/L3/L4 block
(700–1,300 lines, no donor anywhere), a separate ruling. -/
theorem solution {Ω : Type}
    [MeasurableSpace Ω] (Y : CSBPRaw Ω) (ρ : ℝ) (x : Time) (hx : 0 < x)
    (F : Filtration Time (inferInstance : MeasurableSpace Ω))
    (hF : ∀ t : Time, F t = naturalPast Y t)
    (hMart : OriginalLawMartingaleClause Y F ρ x) :
    (∀ t : Time,
      IsProbabilityMeasure ((Y.law x).withDensity (populationDensity Y ρ x t))) ∧
    (∀ (t : Time) (A : Set Ω), MeasurableSet[naturalPast Y t] A →
      ((Y.law x).withDensity (populationDensity Y ρ x t)) A =
        ∫⁻ ω in A, populationDensity Y ρ x t ω ∂ Y.law x) ∧
    (∀ (s t : Time), s ≤ t → ∀ A : Set Ω, MeasurableSet[naturalPast Y s] A →
      ((Y.law x).withDensity (populationDensity Y ρ x t)) A =
        ((Y.law x).withDensity (populationDensity Y ρ x s)) A) := by
  obtain ⟨_, hTop, _⟩ := Kyprianou.Ch10.Grey.population_natural_past Y
  obtain ⟨_hQ, hCons0⟩ :=
    Kyprianou.Ch10.Grey.finite_horizon_size_biased_laws_compatible Y ρ x hx F hMart
  refine ⟨?_, ?_, ?_⟩
  · exact Kyprianou.Ch10.Draft.tilted_mass_one_of_martingale Y F ρ x hx hMart
  · intro t A hA
    rw [withDensity_apply _ (hTop t A hA)]
  · intro s t hst A hA
    exact hCons0 s t hst A ((hF s).symm ▸ hA)

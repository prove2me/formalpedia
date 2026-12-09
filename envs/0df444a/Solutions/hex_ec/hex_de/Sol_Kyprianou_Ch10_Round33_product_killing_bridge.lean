-- Prove2me | solution 1 for Kyprianou.Ch10.Round33.product_killing_bridge
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-09T18:36:25.661511+00:00
-- url     : https://prove2.me/submissions/6028d958-d49d-4585-8227-2bb790bfa6db

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

namespace Kyprianou.Ch10.Round33

theorem product_killing_bridge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ν : Measure Mass) (q : ℝ≥0)
    (hμ : IsProbabilityMeasure μ) (hν : IsProbabilityMeasure ν)
    (hk : Kyprianou.Ch10.Killing.HasExponentialKilling ν id q) :
    Kyprianou.Ch10.Killing.HasExponentialKilling (μ.prod ν) Prod.snd q := by
  intro t
  letI : IsProbabilityMeasure μ := hμ
  letI : IsProbabilityMeasure ν := hν
  have hs : MeasurableSet {p : Ω × Mass | (t : Mass) < p.2} := by
    convert (measurableSet_Ioi.preimage measurable_snd :
      MeasurableSet (Prod.snd ⁻¹' Set.Ioi (t : Mass))) using 1 <;> ext p <;> simp
  rw [Measure.prod_apply hs]
  have hfiber : (fun x : Ω => ν (Prod.mk x ⁻¹' {p : Ω × Mass | (t : Mass) < p.2}))
      = fun _ => ν (Set.Ioi (t : Mass)) := by
    funext x
    apply congrArg ν
    ext p
    simp [Set.mem_preimage, Set.mem_Ioi]
  rw [hfiber]
  have hconst : (∫⁻ (x : Ω), ν (Set.Ioi (t : Mass)) ∂μ)
      = ν (Set.Ioi (t : Mass)) * μ univ := by
    exact MeasureTheory.lintegral_const (ν (Set.Ioi (t : Mass)))
  rw [hconst, measure_univ, mul_one]
  exact hk t

end Kyprianou.Ch10.Round33

theorem solution : ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (ν : Measure Mass) (q : ℝ≥0)
    (hμ : IsProbabilityMeasure μ) (hν : IsProbabilityMeasure ν)
    (hk : Kyprianou.Ch10.Killing.HasExponentialKilling ν id q),
    Kyprianou.Ch10.Killing.HasExponentialKilling (μ.prod ν) Prod.snd q := by
  intro Ω _ μ ν q hμ hν hk
  exact Kyprianou.Ch10.Round33.product_killing_bridge μ ν q hμ hν hk

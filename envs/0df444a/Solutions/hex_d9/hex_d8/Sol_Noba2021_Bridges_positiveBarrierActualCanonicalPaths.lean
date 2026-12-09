-- Prove2me | solution 1 for Noba2021.Bridges.positiveBarrierActualCanonicalPaths
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:12:16.931102+00:00
-- url     : https://prove2.me/submissions/60ace7ac-2599-42df-9724-342da14d3fa2

import Theorems.hex_03.hex_f2.Thm_Noba2021_Bridges_policyBarrierPathBundle
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_db.hex_84.Thm_Noba2021_Bridges_largerBandCanonicalMatch
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_36.hex_d5.Thm_Kyprianou_Ch08_StorageV2_cadlag_capped_skorokhod_fixed_point
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (a x : ℝ) (ha : 0<a) :
    let π := barrier M a x
    ∀ᵐ ω ∂P, ∃ U L : StieltjesFunction ℝ,
      let Y (t : ℝ) := if t<0 then 0 else x+M.X (Real.toNNReal t) ω
      (∀ t<0, U t=0 ∧ L t=0) ∧
      (∀ t : ℝ≥0, U t=π.L t ω ∧ L t=π.R t ω) ∧
      (∀ t, Y t-U t+L t∈Icc 0 a) ∧ U.measure ⟂ₘ L.measure ∧ FP Y a U L := by
  let π := barrier M a x
  have hh := (Noba2021.reflection_exists P F M a x (Or.inl ha)).1
  filter_upwards [hh.1.2.2,hh.2,M.levy.cadlag_ae] with ω ho hb hp
  let p (t : ℝ≥0) := M.X t ω
  let Q (t : ℝ≥0) := x+p t
  let Y (t : ℝ) := if t<0 then 0 else Q t.toNNReal
  have hY : PathHyp Y a := Noba2021.Bridges.initialAtomPathHyp p hp x a ha
  obtain ⟨A,B,hA0,hB0,hAB,hC,hAm,hBm,hS⟩ :=
    Noba2021.Bridges.policyBarrierPathBundle Q _ _ a ha.le ho.1 ho.2.1 ho.2.2.1
      ho.2.2.2.1 ho.2.2.2.2.1 ho.2.2.2.2.2 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  obtain ⟨hAe,hBe⟩ := Noba2021.Bridges.largerBandCanonicalMatch Y a hY A B hA0 hB0 hC hAm hBm
  refine ⟨A,B,fun t ht => ⟨hA0 t ht,hB0 t ht⟩,hAB,hC,hS,?_⟩
  rw [hAe,hBe]
  exact (Kyprianou.Ch08.StorageV2.cadlag_capped_skorokhod_fixed_point Y a hY).1

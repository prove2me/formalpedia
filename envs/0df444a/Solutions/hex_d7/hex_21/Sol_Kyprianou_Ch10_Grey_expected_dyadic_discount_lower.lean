-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.expected_dyadic_discount_lower
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T18:15:35.782374+00:00
-- url     : https://prove2.me/submissions/f708c1d2-81c7-48f2-815c-8bbb5b6e8716

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_50.hex_1f.Thm_Kyprianou_Ch10_Grey_dyadic_occupation_lower_limit
import Theorems.hex_43.hex_d9.Thm_Kyprianou_Ch10_Grey_joint_population_version
import Theorems.hex_15.hex_c7.Thm_Kyprianou_Ch10_Grey_discounted_reverse_fatou

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (hY : HasCadlagPaths Y)
    (x q : Time) (H : ℕ) :
    limsup (fun n : ℕ => ∫⁻ w, Immigration.expNegExtended ((q : Mass) *
        (ENNReal.ofReal ((2 : ℝ)^n)⁻¹ *
          ∑ i ∈ Finset.range (H*2^n), Y.process (((i+1 : ℕ) : Time)/(2 : Time)^n) w))
          ∂Y.law x) atTop ≤
      ∫⁻ w, Immigration.expNegExtended ((q : Mass) *
        ∫⁻ s in Ioc (0 : ℝ) (H : ℝ), Y.process s.toNNReal w ∂volume) ∂Y.law x := by
  let Z := fun (n : ℕ) (w : Ω) => (q : Mass) * (ENNReal.ofReal ((2 : ℝ)^n)⁻¹ *
    ∑ i ∈ Finset.range (H*2^n), Y.process (((i+1 : ℕ) : Time)/(2 : Time)^n) w)
  let A := fun w : Ω => (q : Mass) *
    ∫⁻ s in Ioc (0 : ℝ) (H : ℝ), Y.process s.toNNReal w ∂volume
  have hZ (n : ℕ) : Measurable (Z n) := measurable_const.mul (measurable_const.mul
    (Finset.measurable_sum _ fun i _ => Y.measurable_coordinate _))
  letI : IsProbabilityMeasure (Y.law x) := Y.probability x
  refine discounted_reverse_fatou (Y.law x) Z A hZ ?_
  obtain ⟨F,hF,hEq⟩ := joint_population_version Y hY
  filter_upwards [hY x,hEq x] with w hw hEq
  let G := fun s : Time => (q : Mass) * Y.process s w
  have hRC (s : Time) : Tendsto G (nhdsWithin s (Ici s)) (nhds (G s)) :=
    (ENNReal.continuous_const_mul ENNReal.coe_ne_top).continuousAt.tendsto.comp (hw.1 s)
  have hM : Measurable (fun s : ℝ => Y.process s.toNNReal w) := by
    simp_rw [← hEq]
    exact hF.comp (measurable_real_toNNReal.prodMk measurable_const)
  have h := dyadic_occupation_lower_limit G hRC H
  have hLeft : A w = ∫⁻ s in Ioc (0 : ℝ) (H : ℝ), G s.toNNReal ∂volume := by
    change _ = ∫⁻ s in Ioc (0 : ℝ) (H : ℝ), (q : Mass) * Y.process s.toNNReal w ∂volume
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  rw [hLeft]
  refine h.trans_eq ?_
  congr 1
  funext n
  simp only [Z,G,← Finset.mul_sum]
  ac_rfl

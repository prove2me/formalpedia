-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.small_state_observation_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:04:22.015711+00:00
-- url     : https://prove2.me/submissions/d5a41c0b-dbbe-4525-ab56-3a91c35423f5

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
import Theorems.hex_60.hex_e7.Thm_Kyprianou_Ch10_Grey_small_state_transition_bound
import Theorems.hex_eb.hex_a5.Thm_Kyprianou_Ch10_Grey_first_observation_union_bound

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem solution {Ω ι : Type*} [MeasurableSpace Ω] [LinearOrder ι] [Countable ι]
    (Y : CSBPRaw Ω) (hM : HasPathMarkov Y) (u : ℝ → Time → ℝ)
    (hu : ∀ r : Time, 0 ≤ u (r : ℝ) 1)
    (hL : ∀ x t θ : Time, laplace Y x t θ =
      expNegMass (Real.toNNReal (u (t : ℝ) θ)) (x : Mass))
    (x t δ ε : Time) (hδ : 0 < δ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ r ≤ t, u (r : ℝ) 1 ≤ C)
    (s : ι → Time) (hs : Monotone s) (hst : ∀ i, s i ≤ t) :
    Y.law x ((⋃ i, {w | Y.process (s i) w ≤ (ε : Mass)}) ∩
      {w | (δ : Mass) ≤ Y.process t w}) ≤
      ENNReal.ofReal (C * (ε : ℝ)) / ENNReal.ofReal (1 - Real.exp (-(δ : ℝ))) := by
  letI : IsProbabilityMeasure (Y.law x) := Y.probability x
  obtain ⟨hmono,hmeas,hcoord⟩ := Kyprianou.Ch10.Grey.population_natural_past Y
  let c := ENNReal.ofReal (1 - Real.exp (-(δ : ℝ)))
  let K := ENNReal.ofReal (C * (ε : ℝ)) / c
  have hδR : 0 < (δ : ℝ) := by exact_mod_cast hδ
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδR)))).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  apply Kyprianou.Ch10.Grey.first_observation_union_bound (Y.law x)
    (fun i => naturalPast Y (s i)) (hmono.comp hs) (fun i => hmeas (s i)) _ _
      (fun i => measurableSet_le (hcoord (s i) (s i) le_rfl) measurable_const)
      (measurableSet_le measurable_const (Y.measurable_coordinate t)) K
  intro i B hB hsub
  have he := hM (s i) (t - s i) x B (Ici (δ : Mass)) hB measurableSet_Ici
  rw [add_tsub_cancel_of_le (hst i)] at he
  change Y.law x (B ∩ {w | Y.process t w ∈ Ici (δ : Mass)}) ≤ K * Y.law x B
  rw [he]
  calc
    _ ≤ ∫⁻ _ in B, K ∂Y.law x := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hmeas (s i) B hB)] with w hw
      have hz : Y.process (s i) w ≤ (ε : Mass) := hsub hw
      let z := (Y.process (s i) w).toNNReal
      have htop : Y.process (s i) w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hz
      have hrew : (z : Mass) = Y.process (s i) w := ENNReal.coe_toNNReal htop
      have hze : (z : ℝ) ≤ (ε : ℝ) := by
        have hh : z ≤ ε := ENNReal.coe_le_coe.mp (by rwa [hrew])
        exact_mod_cast hh
      rw [← hrew,extendedTransition_finite]
      have hh := Kyprianou.Ch10.Grey.small_state_transition_bound Y u hL
        z (t - s i) δ (hu (t - s i))
      have hBnd : ENNReal.ofReal (u ((t - s i : Time) : ℝ) 1 * (z : ℝ)) ≤
          ENNReal.ofReal (C * (ε : ℝ)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul
          (hbound (t - s i) tsub_le_self) hze z.coe_nonneg hC)
      exact (ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inl hct)).mpr
        (by rw [mul_comm]; exact hh.trans hBnd)
    _ = K * Y.law x B := by rw [lintegral_const,Measure.restrict_apply_univ]

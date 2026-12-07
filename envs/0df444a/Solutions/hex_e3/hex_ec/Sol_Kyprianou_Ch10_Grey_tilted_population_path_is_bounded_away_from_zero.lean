-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.tilted_population_path_is_bounded_away_from_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T13:46:46.669344+00:00
-- url     : https://prove2.me/submissions/7de6641f-c918-4185-acf5-16c79dcb672f

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_f5.hex_34.Thm_Kyprianou_Ch10_Grey_small_state_observation_bound
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity)

theorem solution {Ω : Type} [MeasurableSpace Ω] {ι : Type} [LinearOrder ι] [Countable ι]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hM : HasPathMarkov Y) (hY : HasIdentifiedMechanism Y T)
    (ρ : ℝ) (x t : Time) (s : ι → Time) (hs : Monotone s) (hst : ∀ i, s i ≤ t) :
    ((Y.law x).withDensity (populationDensity Y ρ x t))
      {w | ∀ k : ℕ, ∃ i : ι, Y.process (s i) w ≤ ((1 / ((k : Time)+1) : Time) : Mass)} = 0 := by
  let P := Y.law x
  let δ (k : ℕ) : Time := 1 / ((k : Time)+1)
  let E := {w | ∀ k : ℕ, ∃ i : ι, Y.process (s i) w ≤ (δ k : Mass)}
  have hE : MeasurableSet E := by
    have he : E = ⋂ k : ℕ, ⋃ i : ι, {w | Y.process (s i) w ≤ (δ k : Mass)} := by
      ext w
      simp [E]
    rw [he]
    exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun i =>
      measurableSet_le (Y.measurable_coordinate _) measurable_const
  obtain ⟨u,hu,hL⟩ := hY
  have hcont : ContinuousOn (fun r : ℝ => u r 1) (Icc 0 (t : ℝ)) :=
    fun r hr => ((hu.2 r hr.1 1).2.continuousWithinAt).mono (fun _ hz => hz.1)
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hcont
  have hbound (r : Time) (hr : r ≤ t) : u (r : ℝ) 1 ≤ C :=
    hC ⟨(r : ℝ),⟨r.coe_nonneg,by exact_mod_cast hr⟩,rfl⟩
  have hCp : 0 ≤ C := (hu.2 0 le_rfl 1).1.trans (by simpa using hbound 0 zero_le)
  have hδ (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have below (r : Time) (hr : 0 < r) : ∃ k : ℕ, δ k ≤ r := by
    have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hrR
    refine ⟨k,?_⟩
    rw [← NNReal.coe_le_coe]
    simpa only [δ,NNReal.coe_div,NNReal.coe_one,NNReal.coe_add,NNReal.coe_natCast] using hk.le
  have hz (k : ℕ) : P (E ∩ {w | (δ k : Mass) ≤ Y.process t w}) = 0 := by
    let c := ENNReal.ofReal (1 - Real.exp (-(δ k : ℝ)))
    have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by exact_mod_cast hδ k))))).ne'
    have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
    have hb (ε : Time) (hε : 0 < ε) : P (E ∩ {w | (δ k : Mass) ≤ Y.process t w}) * c ≤
        ENNReal.ofReal (C * (ε : ℝ)) := by
      apply (ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inl hct)).mp
      refine (measure_mono ?_).trans (Kyprianou.Ch10.Grey.small_state_observation_bound
        Y hM u (fun r => (hu.2 r r.coe_nonneg 1).1) hL x t (δ k) ε (hδ k) C hCp hbound s hs hst)
      intro w hw
      obtain ⟨j,hj⟩ := below ε hε
      obtain ⟨i,hi⟩ := hw.1 j
      exact ⟨mem_iUnion.mpr ⟨i,hi.trans (ENNReal.coe_le_coe.mpr hj)⟩,hw.2⟩
    have hl : Tendsto (fun e : Time => ENNReal.ofReal (C * (e : ℝ)))
        (nhdsWithin 0 (Ioi (0 : Time))) (nhds 0) := by
      have H := ENNReal.continuous_ofReal.comp (continuous_const.mul NNReal.continuous_coe :
        Continuous (fun e : Time => C * (e : ℝ)))
      simpa [Function.comp_def] using H.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : nhdsWithin (0 : Time) (Ioi 0) ≤ nhds 0)
    have H : P (E ∩ {w | (δ k : Mass) ≤ Y.process t w}) * c = 0 := le_antisymm
      (ge_of_tendsto hl (Filter.mem_of_superset (self_mem_nhdsWithin : Ioi (0 : Time) ∈ nhdsWithin 0 (Ioi 0))
        (fun e he => hb e he))) bot_le
    exact (mul_eq_zero.mp H).resolve_right hc
  have hsmall (z : Mass) (hz' : z ≠ 0) : ∃ k, (δ k : Mass) ≤ z := by
    by_cases hf : z = ⊤
    · exact ⟨0,by simp [hf]⟩
    have hP : 0 < z.toNNReal := by
      rw [← ENNReal.coe_pos,ENNReal.coe_toNNReal hf]
      exact pos_iff_ne_zero.mpr hz'
    obtain ⟨k,hk⟩ := below z.toNNReal hP
    exact ⟨k,(ENNReal.coe_le_coe.mpr hk).trans_eq (ENNReal.coe_toNNReal hf)⟩
  have hnull : P (E ∩ {w | Y.process t w ≠ 0}) = 0 := by
    apply le_antisymm _ bot_le
    refine (measure_mono ?_).trans (measure_iUnion_null_iff.mpr hz).le
    intro w hw
    obtain ⟨k,hk⟩ := hsmall (Y.process t w) hw.2
    exact mem_iUnion.mpr ⟨k,hw.1,hk⟩
  change P.withDensity (populationDensity Y ρ x t) E = 0
  rw [withDensity_apply _ hE]
  have hZ : ∀ᵐ w ∂P.restrict E, Y.process t w = 0 := by
    rw [ae_iff]
    change (P.restrict E) {w | Y.process t w = 0}ᶜ = 0
    rw [Measure.restrict_apply (measurableSet_eq_fun (Y.measurable_coordinate t) measurable_const).compl]
    change P ({w | Y.process t w ≠ 0} ∩ E) = 0
    rw [inter_comm]
    exact hnull
  rw [← lintegral_zero (μ := P.restrict E)]
  apply lintegral_congr_ae
  filter_upwards [hZ] with w hw
  simp [populationDensity,hw]

-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.positive_laplace_kernel_continuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T13:17:24.921491+00:00
-- url     : https://prove2.me/submissions/d34fd901-4acd-4d70-93ed-77b78464dde1

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (q : Time) (hq : 0 < q) :
    Continuous (expNegMass q) ∧ Continuous (fun z : Mass => (expNegMass q z).toReal) := by
  have hc : Continuous (expNegMass q) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = ⊤
    · subst z
      rw [continuousAt_iff_punctured_nhds]
      let l := nhdsWithin (⊤ : Mass) {⊤}ᶜ
      have hh : Tendsto (fun z : Mass => (z.toNNReal : Mass)) l (nhds ⊤) := by
        have hi : Tendsto id l (nhds (⊤ : Mass)) := nhdsWithin_le_nhds
        refine hi.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ ⊤)
        exact (ENNReal.coe_toNNReal hz).symm
      have hN := ENNReal.tendsto_coe_nhds_top.mp hh
      have hR : Tendsto (fun z : Mass => z.toReal) l atTop := NNReal.tendsto_coe_atTop.mpr hN
      have hqR : -(q : ℝ) < 0 := neg_lt_zero.mpr (by exact_mod_cast hq)
      have H := Real.tendsto_exp_atBot.comp (hR.atTop_mul_const_of_neg hqR)
      have H' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp H
      simp only [expNegMass,if_true,ENNReal.ofReal_zero] at H' ⊢
      refine H'.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ ⊤)
      simp [expNegMass,hz,Function.comp_def,neg_mul,mul_comm]
    · have H : ContinuousAt (fun z : Mass => ENNReal.ofReal (Real.exp (-((q : ℝ)*z.toReal)))) z :=
        ENNReal.continuous_ofReal.continuousAt.comp
          (Real.continuous_exp.continuousAt.comp (((ENNReal.continuousAt_toReal hz).const_mul _).neg))
      refine H.congr ?_
      filter_upwards [Iio_mem_nhds (lt_top_iff_ne_top.mpr hz)] with a ha
      simp [expNegMass,(show a < ⊤ from ha).ne]
  refine ⟨hc,?_⟩
  rw [continuous_iff_continuousAt]
  intro z
  have hn : expNegMass q z ≠ ⊤ := by unfold expNegMass; split <;> simp
  exact (ENNReal.continuousAt_toReal hn).comp hc.continuousAt

-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.first_strict_negative_contacts_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:11:15.277663+00:00
-- url     : https://prove2.me/submissions/deaeeb53-632f-4352-b259-0482122c5485

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.NNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (w : Ω) (hR : ∀ t : Time, Tendsto (fun s : Time => X.path s w)
      (nhdsWithin t (Ici t)) (nhds (X.path t w)))
    (hInf : Levy.firstStrictNegative X.path w ≠ ⊤)
    (hPos : 0 < Levy.firstStrictNegative X.path w) :
    X.path (Levy.firstStrictNegative X.path w).toNNReal w = 0 := by
  let S := {v : Mass | v ≠ ⊤ ∧ X.path v.toNNReal w < 0}
  let τ : Time := (Levy.firstStrictNegative X.path w).toNNReal
  have hτ : (τ : Mass) = sInf S := ENNReal.coe_toNNReal hInf
  have hτp : 0 < τ := ENNReal.coe_pos.mp (by rw [hτ]; exact hPos)
  have hNonneg (s : Time) (hs : s < τ) : 0 ≤ X.path s w := by
    by_contra! H
    have h := sInf_le (show (s : Mass) ∈ S from ⟨ENNReal.coe_ne_top,by simpa using H⟩)
    rw [← hτ,ENNReal.coe_le_coe] at h
    exact hs.not_ge h
  have hLeft : 0 ≤ X.leftLimit τ w := by
    letI : (nhdsWithin τ (Iio τ)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hτp⟩
    exact ge_of_tendsto (X.left_limit_correct w τ hτp)
      (Filter.mem_of_superset self_mem_nhdsWithin (fun s hs => hNonneg s hs))
  have hR0 : X.path τ w ≤ 0 := by
    by_contra! hf
    have H := (hR τ).eventually (lt_mem_nhds hf)
    obtain ⟨d,hd,hball⟩ := Metric.mem_nhdsWithin_iff.mp H
    let b : Time := Real.toNNReal ((τ : ℝ) + d)
    have hB : (b : ℝ) = (τ : ℝ) + d := Real.coe_toNNReal _ (by positivity)
    have hτb : τ < b := by rw [← NNReal.coe_lt_coe,hB]; linarith
    obtain ⟨v,hv,hvb⟩ := sInf_lt_iff.mp (show sInf S < (b : Mass) by
      rw [← hτ,ENNReal.coe_lt_coe]; exact hτb)
    have hvτ : τ ≤ v.toNNReal := by
      rw [← ENNReal.coe_le_coe,ENNReal.coe_toNNReal hv.1,hτ]
      exact sInf_le hv
    have hvb' : v.toNNReal < b := by
      rw [← ENNReal.coe_lt_coe,ENNReal.coe_toNNReal hv.1]
      exact hvb
    have hdist : v.toNNReal ∈ Metric.ball τ d := by
      rw [Metric.mem_ball,NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hvτ))]
      have hh := NNReal.coe_lt_coe.mpr hvb'
      rw [hB] at hh
      linarith
    exact (not_lt_of_ge (hball ⟨hdist,hvτ⟩).le) hv.2
  exact hR0.antisymm (hLeft.trans (X.no_negative_jump w τ hτp))

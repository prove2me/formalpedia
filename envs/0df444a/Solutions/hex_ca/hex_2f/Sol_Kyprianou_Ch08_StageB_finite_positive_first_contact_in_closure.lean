-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.finite_positive_first_contact_in_closure
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:38:02.191434+00:00
-- url     : https://prove2.me/submissions/e8be5cca-11b6-4e2e-beba-a6fd0ea018b4

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Filter Set Topology
open scoped NNReal Topology

/-- At any finite first positive-time visit to a set, a right-continuous
    path takes a value in its closure. The visit at the infimum itself
    need not be strict or need not have been included as a witness. -/
theorem solution (f : ℝ≥0 → ℝ) (B : Set ℝ) (s : ℝ≥0)
    (hR : ContinuousWithinAt f (Ici s) s)
    (hT : sInf {u : WithTop ℝ≥0 | ∃ t : ℝ≥0,
      0 < t ∧ (t : WithTop ℝ≥0) = u ∧ f t ∈ B} = (s : WithTop ℝ≥0)) :
    f s ∈ closure B := by
  let A : Set (WithTop ℝ≥0) := {u : WithTop ℝ≥0 | ∃ t : ℝ≥0,
    0 < t ∧ (t : WithTop ℝ≥0) = u ∧ f t ∈ B}
  change sInf A = (s : WithTop ℝ≥0) at hT
  by_contra hNot
  have hOpen : IsOpen ((closure B)ᶜ) := isClosed_closure.isOpen_compl
  have hh : f ⁻¹' ((closure B)ᶜ) ∈ 𝓝[Ici s] s := hR (hOpen.mem_nhds hNot)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hh
  let d : ℝ≥0 := ⟨δ, hδ.le⟩
  have hlt : sInf A < ((s+d : ℝ≥0) : WithTop ℝ≥0) := by
    rw [hT, WithTop.coe_lt_coe]
    exact lt_add_of_pos_right _ hδ
  obtain ⟨v, ⟨t, ht, rfl, hB⟩, hts⟩ := sInf_lt_iff.mp hlt
  have hst : s ≤ t := by
    have he : sInf A ≤ (t : WithTop ℝ≥0) := sInf_le ⟨t, ht, rfl, hB⟩
    rwa [hT, WithTop.coe_le_coe] at he
  have htB : t ∈ Metric.ball s δ := by
    change dist (t : ℝ) (s : ℝ) < δ
    have hstR : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hstR)]
    have htR : (t : ℝ) < (s : ℝ)+δ := by
      simp only [WithTop.coe_lt_coe] at hts
      exact_mod_cast hts
    linarith
  exact (hball ⟨htB,hst⟩) (subset_closure hB)

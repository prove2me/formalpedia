-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.finite_first_high_clock_level_is_image_infimum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T03:46:49.843528+00:00
-- url     : https://prove2.me/submissions/a4c0a2d4-b436-404b-879c-9069ce17d491

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution
    (A : Time → Mass) (S : Set Time) (τ : Time)
    (hτ : sInf ((fun s : Time => (s : Mass)) '' S) = (τ : Mass))
    (hA : Monotone A) (hR : ContinuousWithinAt A (Ici τ) τ) :
    sInf (A '' S) = A τ := by
  have H (s : Time) (hs : s ∈ S) : τ ≤ s := by
    apply ENNReal.coe_le_coe.mp
    rw [← hτ]
    exact sInf_le ⟨s,hs,rfl⟩
  apply le_antisymm
  · by_contra! h
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhdsWithin_iff.mp
      (hR.eventually (gt_mem_nhds h))
    let δ : Time := ⟨ε/2, by positivity⟩
    have hδ : 0 < δ := by exact_mod_cast half_pos hε
    have hClose : sInf ((fun s : Time => (s : Mass)) '' S) < ((τ+δ : Time) : Mass) := by
      rw [hτ,ENNReal.coe_lt_coe]
      exact lt_add_of_pos_right _ hδ
    obtain ⟨_,⟨s,hs,rfl⟩,hlt⟩ := sInf_lt_iff.mp hClose
    have hsLe := H s hs
    have hdist : s ∈ Metric.ball τ ε := by
      rw [Metric.mem_ball,NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsLe))]
      have h' : (s : ℝ) < ((τ+δ : Time) : ℝ) := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hlt)
      change (s : ℝ) < (τ : ℝ) + ε/2 at h'
      linarith
    have hh : A s < sInf (A '' S) := hball (show s ∈ Metric.ball τ ε ∩ Ici τ from ⟨hdist,hsLe⟩)
    exact hh.not_ge (sInf_le (show A s ∈ A '' S from ⟨s,hs,rfl⟩))
  · apply le_sInf
    rintro _ ⟨s,hs,rfl⟩
    exact hA (H s hs)


-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.uniformly_bounded_right_history_martingale_converges
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:49:23.884032+00:00
-- url     : https://prove2.me/submissions/5c73d48d-5367-4ac1-8162-433256aca148

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Theorems.hex_3f.hex_d5.Thm_Kyprianou_Ch10_LampertiRepair_bounded_history_martingale_admits_terminal_representation
import Theorems.hex_5f.hex_92.Thm_Kyprianou_Ch10_LampertiRepair_bounded_history_represented_bad_rational_tails_are_null

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem solution
    {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (W : Time → Ω → ℝ)
    (hW : StronglyAdapted F W) (hI : ∀ a, Integrable (W a) P)
    (hPast : ∀ a b : Time, a ≤ b → ∀ A : Set Ω, MeasurableSet[F a] A →
      (∫ w in A, W a w ∂P) = ∫ w in A, W b w ∂P)
    (hR : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => W s w) (Ici t) t)
    (C : ℝ) (hC : 0 ≤ C) (hBound : ∀ᵐ w ∂P, ∀ t : Time, ‖W t w‖ ≤ C) :
    ∀ᵐ w ∂P, ∃ l : ℝ, Tendsto (fun t : Time => W t w) atTop (𝓝 l) := by
  obtain ⟨Z,hI',hZC,hRep,hL1⟩ :=
    Kyprianou.Ch10.LampertiRepair.bounded_history_martingale_admits_terminal_representation P F W hW hI hPast C hC hBound
  let δ (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  let E (j : ℕ) : Set Ω := {w | ∀ N : ℕ, ∃ r : ℚ, (N : Time) ≤ Real.toNNReal (r : ℝ) ∧
        2*δ j ≤ |W (Real.toNNReal (r : ℝ)) w - Z w|}
  have hE (j : ℕ) : P (E j) = 0 :=
    Kyprianou.Ch10.LampertiRepair.bounded_history_represented_bad_rational_tails_are_null P F W Z hW hI hI' hRep hL1 C hBound hZC (δ j) (hδ j)
  have hGood : ∀ᵐ w ∂P, ∀ j : ℕ, w ∉ E j := ae_all_iff.mpr (fun j => by
    rw [ae_iff]
    simp only [not_not]
    change P (E j) = 0
    exact hE j)
  filter_upwards [hGood,hR] with w hw hRight
  refine ⟨Z w,Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  have H := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  obtain ⟨j,hj⟩ := (H.eventually_lt_const (show (2:ℝ)*0 < ε from by simpa using hε)).exists
  have hj' : 2*δ j < ε := hj
  have hn := hw j
  change ¬∀ N : ℕ, ∃ r : ℚ, (N : Time) ≤ Real.toNNReal (r : ℝ) ∧
    2*δ j ≤ |W (Real.toNNReal (r : ℝ)) w-Z w| at hn
  push_neg at hn
  obtain ⟨N,hN⟩ := hn
  refine ⟨(N : Time),?_⟩
  intro t ht
  rw [Real.dist_eq]
  by_contra! h
  have hct : ContinuousWithinAt (fun s : Time => |W s w-Z w|) (Ici t) t :=
    ((hRight t).sub continuousWithinAt_const).abs
  have win : {s : Time | 2*δ j < |W s w-Z w|} ∈ 𝓝[≥] t :=
    hct.tendsto (Ioi_mem_nhds (hj'.trans_le h))
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp win
  obtain ⟨r,hr,hrb⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hb : (t : ℝ) < (b : ℝ))
  have hr0 : 0 ≤ (r : ℝ) := t.coe_nonneg.trans hr.le
  let u := Real.toNNReal (r : ℝ)
  have htu : t < u := NNReal.coe_lt_coe.mp (by simpa only [u,Real.coe_toNNReal _ hr0] using hr)
  have hub : u < b := NNReal.coe_lt_coe.mp (by simpa only [u,Real.coe_toNNReal _ hr0] using hrb)
  exact (hN r (ht.trans htu.le)).not_ge (hb' ⟨htu.le,hub⟩).le

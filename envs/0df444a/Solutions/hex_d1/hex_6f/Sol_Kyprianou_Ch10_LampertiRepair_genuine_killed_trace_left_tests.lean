-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.genuine_killed_trace_left_tests
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:49:57.749033+00:00
-- url     : https://prove2.me/submissions/bc025fb6-66fd-42dc-96aa-6de3fa95e587

import Theorems.hex_2c.hex_ef.Thm_Kyprianou_Ch10_LampertiRepair_first_strict_negative_left_limit_zero
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
open MeasureTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {D : Type} [MeasurableSpace D]
    (X : Levy.PositiveJumpPaths D) (w : D) (C : Mass)
    (hR : ∀ t : Time, ContinuousWithinAt (fun s => X.path s w) (Ici t) t)
    (L : (Time → ℝ × ℝ) → Mass) (seam : (Time → ℝ × ℝ) → ℝ)
    (hSeam : ∀ (f : Time → ℝ) (s : Time) (v : ℝ), 0 < s →
      Tendsto f (𝓝[<] s) (𝓝 v) →
      let p (t : Time) : ℝ × ℝ := if t < s then (f t,0) else (0,1)
      L p = (s : Mass) → seam p = v) :
    let V (t : Time) : ℝ × ℝ := if (t : Mass) < C then (X.path t w,0) else (0,1)
    let B := min (Levy.firstStrictNegative X.path w) C
    (∀ t : Time, (t : Mass) < C → ContinuousWithinAt (fun s => (V s).1) (Ici t) t) ∧
    ((0 : Mass) < B → B < C → Tendsto (fun s => (V s).1) (𝓝[<] B.toNNReal) (𝓝 0)) ∧
    (L V = C → 0 < C → C ≠ ⊤ → Tendsto (fun s => (V s).1) (𝓝[<] C.toNNReal) (𝓝 (seam V))) := by
  let V (t : Time) : ℝ × ℝ := if (t : Mass) < C then (X.path t w,0) else (0,1)
  let B := min (Levy.firstStrictNegative X.path w) C
  have hE (t : Time) (ht : (t : Mass) < C) : (V t).1 = X.path t w := by simp [V,ht]
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have H : ∀ᶠ u : Time in 𝓝[≥] t, (u : Mass) < C :=
      nhdsWithin_le_nhds (ENNReal.continuous_coe.continuousAt.eventually (gt_mem_nhds ht))
    change Tendsto (fun u => (V u).1) (𝓝[≥] t) (𝓝 ((V t).1))
    rw [hE t ht]
    exact (hR t).tendsto.congr' (H.mono fun u hu => (hE u hu).symm)
  · intro hPos hLt
    have ht : B ≠ ⊤ := hLt.ne_top
    have hB : B = Levy.firstStrictNegative X.path w := by
      by_contra h
      have hh : ¬ Levy.firstStrictNegative X.path w ≤ C := fun hle => h (min_eq_left hle)
      exact hLt.ne (min_eq_right (le_of_not_ge hh))
    have hNe : Levy.firstStrictNegative X.path w ≠ ⊤ := hB ▸ ht
    have hLt' : (B.toNNReal : Mass) < C := by rwa [ENNReal.coe_toNNReal ht]
    have H : ∀ᶠ u : Time in 𝓝[<] B.toNNReal, (u : Mass) < C :=
      nhdsWithin_le_nhds (ENNReal.continuous_coe.continuousAt.eventually (gt_mem_nhds hLt'))
    have hl := Kyprianou.Ch10.LampertiRepair.first_strict_negative_left_limit_zero X w hR hNe (hB ▸ hPos)
    rw [← hB] at hl
    exact hl.congr' (H.mono fun u hu => (hE u hu).symm)
  · intro hLvl hPos hFin
    let s := C.toNNReal
    have hc : (s : Mass) = C := ENNReal.coe_toNNReal hFin
    have hs : 0 < s := ENNReal.toNNReal_pos hPos.ne' hFin
    let y := X.leftLimit s w
    have hv (t : Time) : V t = if t < s then (X.path t w,0) else (0,1) := by
      simp only [V,← hc,ENNReal.coe_lt_coe]
    have hv' : V = fun t => if t < s then (X.path t w,0) else (0,1) := funext hv
    have hL : Tendsto (fun t => X.path t w) (𝓝[<] s) (𝓝 y) := X.left_limit_correct w s hs
    have hh := hSeam (fun t => X.path t w) s y hs hL
    rw [← hv'] at hh
    have hS : seam V = y := hh (hLvl.trans hc.symm)
    change Tendsto (fun u => (V u).1) (𝓝[<] s) (𝓝 (seam V))
    rw [hS]
    have H : ∀ᶠ u : Time in 𝓝[<] s, u ∈ Iio s := self_mem_nhdsWithin
    exact hL.congr' (H.mono fun u hu => (hE u ((ENNReal.coe_lt_coe.mpr (show u < s from hu)).trans_eq hc)).symm)

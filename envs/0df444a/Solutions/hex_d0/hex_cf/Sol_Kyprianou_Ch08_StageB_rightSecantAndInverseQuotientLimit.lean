-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.rightSecantAndInverseQuotientLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:29:22.892137+00:00
-- url     : https://prove2.me/submissions/37dcbc91-e8e9-46c9-9036-b4afbc56509d

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Set
open scoped Topology
set_option autoImplicit false

/-- For a convex function with a largest-root parametrization, the
right secants at the largest root and the inverse quotients in the
level parameter converge to the same finite limit. -/
theorem solution (f φ : ℝ → ℝ)
    (hConv : ConvexOn ℝ (Ici (0 : ℝ)) f)
    (hRoot : ∀ q : ℝ, 0 ≤ q → 0 ≤ φ q ∧ f (φ q) = q)
    (hDom : ∀ q : ℝ, 0 ≤ q → ∀ x : ℝ, 0 ≤ x → (φ q < x ↔ q < f x))
    (p : ℝ) (hp : 0 ≤ p) :
    ∃ L : ℝ,
      Tendsto (fun h : ℝ => (f (φ p + h) - f (φ p)) / h) (𝓝[>] 0) (𝓝 L) ∧
      Tendsto (fun h : ℝ => h / (φ (h + p) - φ p)) (𝓝[>] 0) (𝓝 L) := by
  let c := φ p
  have hCp : 0 ≤ c ∧ f c = p := hRoot p hp
  let S : ℝ → ℝ := fun h => (f (c+h)-f c)/h
  have hSpos (h : ℝ) (hh : 0 < h) : 0 ≤ S h := by
    have harg : 0 ≤ c+h := add_nonneg hCp.1 hh.le
    have hval : p < f (c+h) := (hDom p hp (c+h) harg).1
      (show c < c+h from lt_add_of_pos_right _ hh)
    have hl : f c ≤ f (c+h) := by rw [hCp.2]; exact hval.le
    exact div_nonneg (sub_nonneg.mpr hl) hh.le
  have hMono : MonotoneOn S (Ioo (0 : ℝ) 1) := by
    intro x hx y hy hxy
    have hx' : c < c+x := lt_add_of_pos_right _ hx.1
    have hy' : c < c+y := lt_add_of_pos_right _ hy.1
    have h : (f (c+x)-f c)/(c+x-c) ≤ (f (c+y)-f c)/(c+y-c) :=
      hConv.secant_mono (show c ∈ Ici 0 from hCp.1)
        (show c+x ∈ Ici 0 from add_nonneg hCp.1 hx.1.le)
        (show c+y ∈ Ici 0 from add_nonneg hCp.1 hy.1.le)
        hx'.ne' hy'.ne' (add_le_add_right hxy c)
    simpa only [S, add_sub_cancel_left] using h
  have hBdd : BddBelow (S '' Ioo (0 : ℝ) 1) := ⟨0,by
    rintro _ ⟨h,hh,rfl⟩
    exact hSpos h hh.1⟩
  have hn : (Ioo (0 : ℝ) 1).Nonempty := ⟨1/2, by norm_num⟩
  have hL := hMono.tendsto_nhdsWithin_Ioo_right hn hBdd
  refine ⟨sInf (S '' Ioo (0 : ℝ) 1),hL,?_⟩
  let R : ℝ → ℝ := fun h => φ (p+h)-c
  have hRpos (h : ℝ) (hh : 0 < h) : 0 < R h := by
    have hf := hRoot (p+h) (add_nonneg hp hh.le)
    have hl : p < f (φ (p+h)) := by rw [hf.2]; linarith
    exact sub_pos.mpr ((hDom p hp (φ (p+h)) hf.1).2 hl)
  have hPos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have hR : Tendsto R (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_order.mpr ⟨?_,?_⟩, ?_⟩
    · intro a ha
      filter_upwards [hPos] with h hh
      exact ha.trans (hRpos h hh)
    · intro e he
      have harg : 0 ≤ c+e := add_nonneg hCp.1 he.le
      have hgap : 0 < f (c+e)-p := sub_pos.mpr
        ((hDom p hp (c+e) harg).1 (show c < c+e from lt_add_of_pos_right _ he))
      have hNear : ∀ᶠ h : ℝ in 𝓝[>] 0, h < f (c+e)-p :=
        nhdsWithin_le_nhds (Iio_mem_nhds hgap)
      filter_upwards [hPos,hNear] with h hh hhs
      have hf : p+h < f (c+e) := by linarith
      have hlt := (hDom (p+h) (add_nonneg hp hh.le) (c+e) harg).2 hf
      change φ (p+h)-c < e
      linarith
    · filter_upwards [hPos] with h hh
      exact hRpos h hh
  apply (hL.comp hR).congr'
  filter_upwards [hPos] with h hh
  change (f (c+R h)-f c)/R h = h/(φ (h+p)-φ p)
  have hr : c+R h = φ (p+h) := by dsimp [R]; ring
  rw [hr,(hRoot (p+h) (add_nonneg hp hh.le)).2,hCp.2,add_sub_cancel_left]
  dsimp only [R,c]
  rw [add_comm h p]

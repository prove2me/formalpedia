-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.killing_seam_restore_path
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:48:59.318768+00:00
-- url     : https://prove2.me/submissions/666c11d1-02c7-4b2c-93c6-a0309934ccf0

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {D : Type*} [MeasurableSpace D]
    (L : (ℝ≥0 → ℝ × ℝ) → ℝ≥0∞) (hL : Measurable L)
    (seam : (ℝ≥0 → ℝ × ℝ) → ℝ) (hSeam : Measurable seam)
    (Z : ℝ≥0 × D → ℝ) (hZ : Measurable Z) :
    let restore (u : (ℝ≥0 → ℝ × ℝ) × D) (t : ℝ≥0) :=
      if (t : ℝ≥0∞) < L u.1 then (u.1 t).1 else
        seam u.1 + Z (t - (L u.1).toNNReal,u.2)
    Measurable (fun u => (restore u,L u.1)) ∧
    (∀ (f : ℝ≥0 → ℝ) (s : ℝ≥0) (v : ℝ) (w : D),
      let p (t : ℝ≥0) := if t < s then (f t,0) else (0,1)
      L p = (s : ℝ≥0∞) → seam p = v →
      restore (p,w) = fun t => if t < s then f t else v + Z (t-s,w)) ∧
    (∀ (f : ℝ≥0 → ℝ) (w : D),
      let p (t : ℝ≥0) := (f t,(0 : ℝ))
      L p = ⊤ → restore (p,w) = f) := by
  let restore (u : (ℝ≥0 → ℝ × ℝ) × D) (t : ℝ≥0) :=
    if (t : ℝ≥0∞) < L u.1 then (u.1 t).1 else
      seam u.1 + Z (t - (L u.1).toNNReal,u.2)
  have hR : Measurable restore := by
    apply measurable_pi_lambda
    intro t
    have hτ : Measurable (fun z : (ℝ≥0 → ℝ × ℝ) × D => t - (L z.1).toNNReal) :=
      measurable_const.sub ((hL.comp measurable_fst).ennreal_toNNReal)
    exact (measurable_fst.comp ((measurable_pi_apply t).comp measurable_fst)).piecewise
      (measurableSet_lt measurable_const (hL.comp measurable_fst))
      ((hSeam.comp measurable_fst).add (hZ.comp (hτ.prodMk measurable_snd)))
  refine ⟨hR.prodMk (hL.comp measurable_fst),?_,?_⟩
  · intro f s v w p hLp hs
    funext t
    change (if (t : ℝ≥0∞) < L p then (p t).1 else seam p + Z (t - (L p).toNNReal,w)) = _
    rw [hLp,hs,ENNReal.toNNReal_coe]
    by_cases h : t < s <;> simp [h,p]
  · intro f w p hLp
    funext t
    change (if (t : ℝ≥0∞) < L p then (p t).1 else seam p + Z (t - (L p).toNNReal,w)) = _
    simp [p,hLp]


-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.killing_left_trace_seam
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:52:51.266437+00:00
-- url     : https://prove2.me/submissions/597447b7-dda4-43fa-9d67-beb3dcb08762

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false


theorem solution (k : ℕ → ℝ≥0 → ℕ) (d : ℕ → ℕ → ℝ≥0)
    (hk : ∀ n, Measurable (k n))
    (hGrid : ∀ s : ℝ≥0, 0 < s →
      (∀ n, d n (k n s) < s) ∧ Tendsto (fun n => d n (k n s)) atTop (𝓝[<] s))
    (L : (ℝ≥0 → ℝ × ℝ) → ℝ≥0∞) (hL : Measurable L) :
    let seam (p : ℝ≥0 → ℝ × ℝ) := limsup
      (fun n => (p (d n (k n (L p).toNNReal))).1) atTop
    Measurable seam ∧
    ∀ (f : ℝ≥0 → ℝ) (s : ℝ≥0) (v : ℝ), 0 < s →
      Tendsto f (𝓝[<] s) (𝓝 v) →
      let p (t : ℝ≥0) := if t < s then (f t,0) else (0,1)
      L p = (s : ℝ≥0∞) → seam p = v := by
  let sample (n : ℕ) (p : ℝ≥0 → ℝ × ℝ) : ℝ :=
    (p (d n (k n (L p).toNNReal))).1
  have hm (n : ℕ) : Measurable (sample n) := by
    have hj : Measurable (fun p => k n (L p).toNNReal) :=
      (hk n).comp (ENNReal.measurable_toNNReal.comp hL)
    have hprod : Measurable (fun q : (ℝ≥0 → ℝ × ℝ) × ℕ => (q.1 (d n q.2)).1) :=
      measurable_from_prod_countable_left (fun j => (measurable_pi_apply (d n j)).fst)
    exact hprod.comp (measurable_id.prodMk hj)
  refine ⟨Measurable.limsup hm, ?_⟩
  intro f s v hs hleft p hLp
  obtain ⟨hbelow, happroach⟩ := hGrid s hs
  have hsample (n : ℕ) : sample n p = f (d n (k n s)) := by
    simp only [sample, hLp, ENNReal.toNNReal_coe]
    change (ite (d n (k n s) < s) (f (d n (k n s)), (0 : ℝ)) (0,1)).1 = _
    rw [if_pos (hbelow n)]
  have hlim : Tendsto (fun n => sample n p) atTop (𝓝 v) := by
    rw [show (fun n => sample n p) = (f ∘ fun n => d n (k n s)) from funext hsample]
    exact hleft.comp happroach
  exact hlim.limsup_eq

-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.infimumReflectionPreservesStoppedLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:45:36.386029+00:00
-- url     : https://prove2.me/submissions/3f9c839e-5b8d-4640-896c-c2c6c8af25c0

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set Topology Kyprianou.Ch08
open scoped NNReal Topology
set_option autoImplicit false

theorem solution (f : ℝ≥0 → ℝ)
    (hbd : ∀ t : ℝ≥0, BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = f s})
    (t : ℝ≥0) (u : ℕ → ℝ≥0) (hu : ∀ n, u n ≤ t)
    (ht : Tendsto u atTop (𝓝 t))
    (hf : Tendsto (fun n => f (u n)) atTop (𝓝 (f t))) (x : ℝ) :
    Tendsto (fun n => reflectAtInf (fun s (_ : Unit) => f s) x (u n) ())
      atTop (𝓝 (reflectAtInf (fun s (_ : Unit) => f s) x t ())) := by
  let A (r : ℝ≥0) : Set ℝ := {z | ∃ s : ℝ≥0, s ≤ r ∧ z = f s}
  let m (r : ℝ≥0) : ℝ := sInf (A r)
  have hNe (r : ℝ≥0) : (A r).Nonempty := ⟨f r, r, le_rfl, rfl⟩
  have hLower (n : ℕ) : m t ≤ m (u n) := by
    apply le_csInf (hNe _)
    rintro z ⟨s, hs, rfl⟩
    exact csInf_le (hbd t) ⟨s, hs.trans (hu n), rfl⟩
  have hUpper (b : ℝ) (hb : m t < b) : ∀ᶠ n in atTop, m (u n) < b := by
    obtain ⟨z, ⟨s, hs, rfl⟩, hz⟩ := (csInf_lt_iff (hbd t) (hNe t)).mp hb
    rcases hs.eq_or_lt with hst | hst
    · subst s
      filter_upwards [hf.eventually (Iio_mem_nhds hz)] with n hn
      exact (csInf_le (hbd (u n)) ⟨u n, le_rfl, rfl⟩).trans_lt hn
    · filter_upwards [ht.eventually (Ioi_mem_nhds hst)] with n hn
      exact (csInf_le (hbd (u n)) ⟨s, hn.le, rfl⟩).trans_lt hz
  have hm : Tendsto (fun n => m (u n)) atTop (𝓝 (m t)) := by
    apply tendsto_order.2
    exact ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hLower n), hUpper⟩
  exact hf.sub (hm.min tendsto_const_nhds)

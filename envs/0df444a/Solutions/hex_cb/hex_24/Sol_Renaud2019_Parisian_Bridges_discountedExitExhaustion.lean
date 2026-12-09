-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.discountedExitExhaustion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:52:25.874476+00:00
-- url     : https://prove2.me/submissions/3c8d516e-e7bf-4b88-bb31-c78c99d97fd9

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Filter Set
open scoped ENNReal Topology

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Ω → ℝ≥0∞) (A : ℕ → Ω → ℝ≥0∞)
    (hT : Measurable T) (hA : ∀ n, Measurable (A n))
    (hm : ∀ ω, Monotone (fun n => A n ω))
    (hfin : ∀ ω, T ω < ⊤ → ∃ n, T ω < A n ω)
    (g : Ω → ℝ≥0∞) (hg : Measurable g) (htop : ∀ ω, T ω = ⊤ → g ω = 0) :
    Tendsto (fun n => ∫⁻ ω, (if T ω < A n ω then g ω else 0) ∂P) atTop
      (𝓝 (∫⁻ ω, g ω ∂P)) := by
  let f (n : ℕ) (ω : Ω) : ℝ≥0∞ := if T ω < A n ω then g ω else 0
  have hf (n : ℕ) : Measurable (f n) :=
    Measurable.ite (measurableSet_lt hT (hA n)) hg measurable_const
  have hmf : Monotone f := by
    intro i j hij ω
    by_cases h : T ω < A i ω
    · simp [f,h,h.trans_le (hm ω hij)]
    · simp [f,h]
  have hsup (ω : Ω) : (⨆ n, f n ω) = g ω := by
    apply le_antisymm
    · apply iSup_le
      intro n
      by_cases h : T ω < A n ω <;> simp [f,h]
    · rcases lt_or_eq_of_le (le_top : T ω ≤ ⊤) with h | h
      · obtain ⟨n,hn⟩ := hfin ω h
        exact le_iSup_of_le n (by simp [f,hn])
      · simp [htop ω h]
  have h :=
    tendsto_atTop_iSup (fun i j hij => lintegral_mono (hmf hij) :
      Monotone (fun n => ∫⁻ ω, f n ω ∂P))
  rw [← lintegral_iSup hf hmf] at h
  simpa only [hsup] using h

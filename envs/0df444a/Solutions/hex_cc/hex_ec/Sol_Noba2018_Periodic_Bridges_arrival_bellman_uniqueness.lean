-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.arrival_bellman_uniqueness
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:07:08.265074+00:00
-- url     : https://prove2.me/submissions/0433f484-b699-42d3-a4f8-675febdf5ed5

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution {S E : Type*} [MeasurableSpace E]
    (K : S → Measure E) (cash : E → ℝ≥0∞) (reset : E → S)
    (ρ C : ℝ≥0∞) (hρ : ρ < 1) (hC : C ≠ ⊤)
    (hmass : ∀ x, K x univ ≤ ρ)
    (F : S → ℝ≥0∞) (Fstep : ∀ x, F x = ∫⁻ y, cash y + F (reset y) ∂K x)
    (hreset : ∀ y, F (reset y) ≤ C)
    (v : ℕ → S → ℝ≥0∞) (vzero : ∀ x, v 0 x = 0)
    (vstep : ∀ n x, v (n+1) x = ∫⁻ y, cash y + v n (reset y) ∂K x) :
    ∀ x, F x = ⨆ n, v n x := by
  have hv : ∀ n x, v n x ≤ F x := by
    intro n
    induction n with
    | zero =>
      intro x
      simp [vzero]
    | succ n ih =>
      intro x
      rw [vstep,Fstep x]
      exact lintegral_mono (fun y => add_le_add_right (ih (reset y)) _)
  have step (n : ℕ) (ih : ∀ y, F (reset y) ≤ v n (reset y) + ρ^n*C) (x : S) :
      F x ≤ v (n+1) x + ρ^(n+1)*C := by
    rw [Fstep x,vstep]
    calc
      _ ≤ ∫⁻ y, (cash y + v n (reset y)) + ρ^n*C ∂K x := by
        apply lintegral_mono
        intro y
        change cash y + F (reset y) ≤ (cash y + v n (reset y)) + ρ^n*C
        rw [add_assoc]
        exact add_le_add_right (ih y) _
      _ = (∫⁻ y, cash y + v n (reset y) ∂K x) + (ρ^n*C)*K x univ := by
        rw [lintegral_add_right _ measurable_const,lintegral_const]
      _ ≤ _ := by
        apply add_le_add_right
        simpa [pow_succ,mul_assoc,mul_left_comm,mul_comm] using
          mul_le_mul_right (hmass x) (ρ^n*C)
  have he : ∀ n y, F (reset y) ≤ v n (reset y) + ρ^n*C := by
    intro n
    induction n with
    | zero =>
      intro y
      simpa only [vzero,pow_zero,one_mul,zero_add] using hreset y
    | succ n ih =>
      intro y
      exact step n ih (reset y)
  intro x
  apply le_antisymm _ (iSup_le (fun n => hv n x))
  have hi (n : ℕ) : F x ≤ (⨆ k, v k x) + ρ^(n+1)*C :=
    (step n (he n) x).trans (add_le_add_left (le_iSup (fun k => v k x) (n+1)) _)
  have hP : Tendsto (fun n : ℕ => ρ^(n+1)) atTop (𝓝 0) :=
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hρ).comp (tendsto_add_atTop_nat 1)
  have hE : Tendsto (fun n : ℕ => ρ^(n+1)*C) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hP (Or.inr hC)
  exact ge_of_tendsto
    (by simpa using (tendsto_const_nhds (x := ⨆ k, v k x)).add hE)
    (Eventually.of_forall hi)

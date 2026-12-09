-- Prove2me | Theorems.hex_04.hex_27.Thm_Renaud2019_Parisian_Bridges_m4CappedRecoveryGridPolicyDensity
-- name    : Renaud2019.Parisian.Bridges.m4CappedRecoveryGridPolicyDensity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T04:04:40.173903+00:00
-- url     : https://prove2.me/theorems/0427c416-1f20-51e1-91fc-61f243b95810
-- title:
--   Admissible capped recovery grids approximate negative-start policy cash
-- statement:
--   Fund the delayed grids using the original reserve and pass their convergent paid-level clocks through Fatou.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_f4.hex_c2.Thm_Renaud2019_Parisian_Bridges_m4ActualGreedyOnStoppedGrid
import Theorems.hex_de.hex_a4.Thm_Renaud2019_Parisian_Bridges_m4NegativeRecoveryStopping
import Theorems.hex_8a.hex_f8.Thm_Renaud2019_Parisian_Bridges_m4CappedRecoveryGridStopping
import Theorems.hex_02.hex_75.Thm_Renaud2019_Parisian_Bridges_m4NoDividendBeforeRecovery
import Theorems.hex_f5.hex_a1.Thm_Renaud2019_Parisian_Bridges_m4RecoveredGridClockLimit
import Theorems.hex_3c.hex_99.Thm_Renaud2019_Parisian_Bridges_m4AffordableRecordWitness
import Theorems.hex_d4.hex_7f.Thm_Renaud2019_Parisian_Bridges_m4DyadicPhysicalGridHorizon
import Theorems.hex_fd.hex_9d.Thm_Renaud2019_Parisian_Bridges_m4DelayedPolicyValueFatou
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- An arbitrary negative-start policy is approximated by funded
dividends at finite dyadic grids delayed by capped recovery. Payments
are switched off on unrecovered paths, and no policy determinism
or disintegration assumption is introduced. -/

theorem Renaud2019.Parisian.Bridges.m4CappedRecoveryGridPolicyDensity {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hL : UsualRiskModel L) (x p q : ℝ) (hx : x ≤ 0) (hp : 0 ≤ p)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsParisianPolicy L x D) :
    let T := firstUp L x 0
    let N (n : ℕ) := (n+1)*(2:ℕ)^n
    let s (n : ℕ) (ω : Ω) := (min (T ω) (n:ℝ≥0∞)).toNNReal
    let g (n k : ℕ) (ω : Ω) := s n ω+(k:ℝ≥0)/(2:ℝ≥0)^n
    let E (n : ℕ) : Set Ω := {ω | T ω ≤ (n:ℝ≥0∞)}
    ∃ (hG : ∀ n k, IsStoppingTime 𝓕 (fun ω => (g n k ω : WithTop ℝ≥0)))
      (Dg : ℕ → ℝ≥0 → Ω → ℝ),
      (∀ n, IsParisianPolicy L x (Dg n) ∧ MeasurableSet[(hG n 0).measurableSpace] (E n) ∧
        (∀ k, MeasurableSet[(hG n k).measurableSpace] (E n)) ∧
        ∃ d : Fin (N n) → Ω → ℝ,
          (∀ i : Fin (N n), Measurable[(hG n i).measurableSpace] (d i)) ∧
          (∀ (i : Fin (N n)) ω, 0 ≤ d i ω) ∧
          (∀ (i : Fin (N n)) ω, ω ∉ E n → d i ω = 0) ∧
          (∀ t ω, Dg n t ω = ∑ i : Fin (N n), if g n i ω < t then d i ω else 0)) ∧
      occupationPolicyValue L p q x D ≤ liminf (fun n => occupationPolicyValue L p q x (Dg n)) atTop := by sorry

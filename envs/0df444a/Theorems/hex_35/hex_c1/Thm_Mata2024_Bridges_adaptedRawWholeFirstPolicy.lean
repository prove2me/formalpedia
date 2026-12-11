-- Prove2me | Theorems.hex_35.hex_c1.Thm_Mata2024_Bridges_adaptedRawWholeFirstPolicy
-- name    : Mata2024.Bridges.adaptedRawWholeFirstPolicy
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:50:25.971925+00:00
-- url     : https://prove2.me/theorems/35c1d25b-4adc-52ef-a02a-6b74af4e170b
-- title:
--   Adapted Raw Whole First Policy
-- statement:
--   Adapted Raw Whole First Policy. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.adaptedRawWholeFirstPolicy {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) (G : (t : ℝ≥0)→(Iic t→ℝ)→ℝ)
    (hmG : ∀ t, Measurable (G t)) (A : ℝ≥0×(ℝ≥0→ℝ)→ℝ) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    (∀ t Y, A (t,Y) = limUnder atTop (fun n => G (d n (C n t)) (fun s => Y s.val))) →
    ∃ B : ℝ≥0→Ω→ℝ, Adapted (S.Fmap i) B ∧
      ∀ᵐ ω ∂S.Pmap i, ∀ t < S.hold 0 ω, B t ω = A (t,S.driver (0,i) ω) := by sorry

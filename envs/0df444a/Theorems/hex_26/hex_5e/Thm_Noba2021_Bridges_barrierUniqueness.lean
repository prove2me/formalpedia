-- Prove2me | Theorems.hex_26.hex_5e.Thm_Noba2021_Bridges_barrierUniqueness
-- name    : Noba2021.Bridges.barrierUniqueness
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:27:25.095884+00:00
-- url     : https://prove2.me/theorems/265e88ed-b47b-5f13-8928-1f3b6a5aa57e
-- title:
--   Almost-sure uniqueness of double reflection
-- statement:
--   Any two admissible benchmark policies satisfying the same double-barrier support axioms agree almost surely at every time.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_03.hex_f2.Thm_Noba2021_Bridges_policyBarrierPathBundle
import Theorems.hex_12.hex_df.Thm_Noba2021_Bridges_stieltjesRegulatorPairUnique
import Mathlib.Tactic
open Noba2021 MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.barrierUniqueness {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (a x : ℝ) (ha : 0 ≤ a)
    (π ρ : Policy Ω) (hπ : IsBarrier M a x π) (hρ : IsBarrier M a x ρ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, π.L t ω = ρ.L t ω ∧ π.R t ω = ρ.R t ω := by sorry

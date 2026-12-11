-- Prove2me | Theorems.hex_23.hex_29.Thm_Mata2024_Bridges_adaptedFirstSettlement
-- name    : Mata2024.Bridges.adaptedFirstSettlement
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:50:58.684833+00:00
-- url     : https://prove2.me/theorems/2329871e-c511-5048-9d2e-33d126791daa
-- title:
--   Adapted First Settlement
-- statement:
--   Adapted First Settlement. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.adaptedFirstSettlement {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) (x : ℝ)
    (L R : ℝ≥0×(ℝ≥0→ℝ)→ℝ) (hmL : Measurable L) (hmR : Measurable R)
    (hLocalL : ∀ X Y T t, t<T → (∀ s<T,X s = Y s) → L (t,X) = L (t,Y))
    (hLocalR : ∀ X Y T t, t<T → (∀ s<T,X s = Y s) → R (t,X) = R (t,Y))
    (hPath : ∀ᵐ ω ∂S.Pmap i,
      let A (t : ℝ≥0) := L (t,S.driver (0,i) ω)
      let B (t : ℝ≥0) := R (t,S.driver (0,i) ω)
      Monotone A ∧ Monotone B ∧ 0 ≤ A 0 ∧ 0 ≤ B 0 ∧
        (∀ t, ContinuousWithinAt A (Ici t) t) ∧ (∀ t, ContinuousWithinAt B (Ici t) t)) :
    let l (ω : Ω) := leftLim (fun a : ℝ => L (a.toNNReal,S.driver (0,i) ω)) (S.hold 0 ω:ℝ)
    let r (ω : Ω) := leftLim (fun a : ℝ => R (a.toNNReal,S.driver (0,i) ω)) (S.hold 0 ω:ℝ)
    let y (ω : Ω) := x+S.X (S.hold 0 ω) ω-l ω+r ω
    Adapted (S.Fmap i) (fun t ω => if S.hold 0 ω ≤ t then (l ω,r ω,y ω,S.state 1 ω) else (0,0,0,i)) := by sorry

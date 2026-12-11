-- Prove2me | Theorems.hex_44.hex_e5.Thm_Mata2024_Bridges_switchPrepareTailForSplice
-- name    : Mata2024.Bridges.switchPrepareTailForSplice
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:54:53.356002+00:00
-- url     : https://prove2.me/theorems/44e57779-15c0-5418-873d-b35d61d88440
-- title:
--   Switch Prepare Tail For Splice
-- statement:
--   Switch Prepare Tail For Splice. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.switchPrepareTailForSplice {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (z : E→ℕ→ℝ) (ρ : E→ℕ→Policy Ω) (hρ : ∀ j n,switchAdmissible S j (z j n) (ρ j n)) :
    let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
    let U := (ℕ→E×ℝ≥0)×(((ℕ×E)→(ℝ≥0→ℝ))×(A→ℝ))
    let P (n : ℕ) (ω : Ω) : U :=
      (fun k => (S.state (n+k+1) ω,S.hold (n+k) ω),
        fun a => S.driver (a.1+n,a.2) ω,fun a => S.mark (a.val.1+n,a.val.2.1,a.val.2.2) ω)
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C₀ (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    ∃ (V : E→ℝ≥0×U→ℝ×E) (g h : E→ℕ→(t : ℝ≥0)→(Iic t→ℝ×E)→ℝ) (L R : E→ℕ→ℝ≥0×U→ℝ),
      (∀ j, Measurable (V j)) ∧ (∀ j n t, Measurable (g j n t)) ∧ (∀ j n t, Measurable (h j n t)) ∧
      (∀ j n, Measurable (L j n)) ∧ (∀ j n, Measurable (R j n)) ∧
      (∀ j n t u, L j n (t,u) = limUnder atTop (fun m => g j n (d m (C₀ m t)) (fun s => V j (s.val,u)))) ∧
      (∀ j n t u, R j n (t,u) = limUnder atTop (fun m => h j n (d m (C₀ m t)) (fun s => V j (s.val,u)))) ∧
      (∀ j, ∀ᵐ ω ∂S.Pmap j, ∀ t,V j (t,P 0 ω) = (S.X t ω,S.H t ω)) ∧
      (∀ j, ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t,
        V j (t,P 1 ω) = (S.X (S.hold 0 ω+t) ω - S.X (S.hold 0 ω) ω,S.H (S.hold 0 ω+t) ω)) ∧
      (∀ j, ∀ᵐ ω ∂S.Pmap j, ∀ n t,
        L j n (t,P 0 ω) = (ρ j n).L t ω ∧ R j n (t,P 0 ω) = (ρ j n).R t ω) ∧
      ∀ᵐ ω ∂S.Pmap i, ∀ n : ℕ,
        let j := S.state 1 ω
        let f (t : ℝ≥0) := L j n (t,P 1 ω)
        let g (t : ℝ≥0) := R j n (t,P 1 ω)
        Monotone f ∧ Monotone g ∧ 0 ≤ f 0 ∧ 0 ≤ g 0 ∧
          (∀ t, ContinuousWithinAt f (Ici t) t) ∧ (∀ t, ContinuousWithinAt g (Ici t) t) ∧
          ∀ t, 0 ≤ z j n+(V j (t,P 1 ω)).1-f t+g t := by sorry

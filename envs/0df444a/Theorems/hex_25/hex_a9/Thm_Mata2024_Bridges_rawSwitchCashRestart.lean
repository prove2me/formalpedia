-- Prove2me | Theorems.hex_25.hex_a9.Thm_Mata2024_Bridges_rawSwitchCashRestart
-- name    : Mata2024.Bridges.rawSwitchCashRestart
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:31:07.190068+00:00
-- url     : https://prove2.me/theorems/25a9c8bf-d56c-5c1d-87b5-70df7b4f8cce
-- title:
--   Raw Switch Cash Restart
-- statement:
--   Raw Switch Cash Restart. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem Mata2024.Bridges.rawSwitchCashRestart {E : Type} [DecidableEq E] (q : E→ℝ) (i : E) (x : ℝ)
    (B : E → ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ) (F : E → ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ≥0∞) :
    let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
    let U := (ℕ→E×ℝ≥0)×(((ℕ×E)→(ℝ≥0→ℝ))×(A→ℝ))
    let state (i : E) (p : U) (n : ℕ) := if n = 0 then i else (p.1 (n-1)).1
    let hold (p : U) (n : ℕ) := (p.1 n).2
    let drv (i : E) (p : U) (n : ℕ) := p.2.1 (n,state i p n)
    let mark (i : E) (p : U) (n : ℕ) :=
      if h : state i p n ≠ state i p (n+1) then p.2.2 ⟨(n,state i p n,state i p (n+1)),h⟩ else 0
    let z (i : E) (x : ℝ) (p : U) : ℕ → ℝ := Nat.rec x (fun n y => B (state i p n) (hold p n,y,drv i p n)+mark i p n)
    let d (i : E) (p : U) (n : ℕ) := ENNReal.ofReal (Real.exp (-(∑ k ∈ Finset.range n,q (state i p k)*(hold p k:ℝ))))
    let cash (i : E) (x : ℝ) (p : U) := ∑' n,d i p n * F (state i p n) (hold p n,z i x p n,drv i p n)
    let shift (p : U) : U :=
      (fun n => p.1 (n+1),fun a => p.2.1 (a.1+1,a.2),fun a => p.2.2 ⟨(a.val.1+1,a.val.2),a.property⟩)
    ∀ p : U, cash i x p = F i (hold p 0,x,drv i p 0) +
      d i p 1 * cash (state i p 1) (z i x p 1) (shift p) := by sorry

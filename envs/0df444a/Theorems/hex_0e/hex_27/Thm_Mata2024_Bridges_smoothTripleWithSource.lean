-- Prove2me | Theorems.hex_0e.hex_27.Thm_Mata2024_Bridges_smoothTripleWithSource
-- name    : Mata2024.Bridges.smoothTripleWithSource
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:35:57.771735+00:00
-- url     : https://prove2.me/theorems/0e278acf-8db2-5990-9895-3814958900f7
-- title:
--   Three one-sided averages with the running source retained
-- statement:
--   Three successive positive averages yield a globally smooth value function with bounded higher derivatives and retain the original nondecreasing running source in the verification inequality.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.smoothTripleWithSource {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w d e : ℝ → ℝ) (hw₁ : Cline1 w d) (hw₂ : ¬ BV M → Cline2 w d e)
    (β q ε : ℝ) (hβ : 0 < β) (hε : 0 < ε) (hw : Slopes w β)
    (p : ℝ → ℝ) (hp : MonotoneOn p (Ici 0))
    (hG : ∀ x > 0, generator M w d e x-q*w x+p x ≤ 0) :
    ∃ G : ℝ → ℝ, Slopes G β ∧ LipschitzWith (⟨β,hβ.le⟩:ℝ≥0) G ∧ ContDiff ℝ 3 G ∧
      (∀ x, |G x-w x| ≤ 6*β*ε) ∧
      (∃ B₂ B₃ : ℝ, 0 ≤ B₂ ∧ 0 ≤ B₃ ∧
        (∀ x, |iteratedDeriv 2 G x|≤B₂) ∧ (∀ x, |iteratedDeriv 3 G x|≤B₃)) ∧
      ∀ x ≥ 0, generator M G (deriv G) (iteratedDeriv 2 G) x-q*G x+p x ≤ 0 := by sorry

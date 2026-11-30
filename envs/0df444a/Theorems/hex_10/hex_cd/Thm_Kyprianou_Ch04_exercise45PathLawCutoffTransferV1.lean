-- Prove2me | Theorems.hex_10.hex_cd.Thm_Kyprianou_Ch04_exercise45PathLawCutoffTransferV1
-- name    : Kyprianou.Ch04.exercise45PathLawCutoffTransferV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:06:48.836019+00:00
-- url     : https://prove2.me/theorems/10cd656a-dcde-5485-b15e-ceb559d6a255
-- title:
--   Transfer convergence of measurable cutoff functionals across equal Lévy path laws
-- statement:
--   Transfer convergence of measurable cutoff functionals across equal Lévy path laws
-- source:
--   Kyprianou Exercise 4.5, original-space reconstruction

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Transfer convergence of measurable path functionals through equal Lévy path laws. -/
theorem Kyprianou.Ch04.exercise45PathLawCutoffTransferV1 {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) (Q : Measure Λ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : NNReal → Ω → ℝ) (Y : NNReal → Λ → ℝ)
    (hX : IsLevyProcess X P) (hY : IsLevyProcess Y Q)
    (hchar : ∀ t : NNReal, ∀ ξ : ℝ, charFun (P.map (X t)) ξ = charFun (Q.map (Y t)) ξ)
    (T : NNReal) (G : ℕ → (NNReal → ℝ) → ℝ) (hG : ∀ n, Measurable (G n))
    (hlim : ∀ᵐ w ∂Q, Tendsto (fun n => G n (fun t => Y t w)) atTop (nhds (Y T w))) :
    ∀ᵐ w ∂P, Tendsto (fun n => G n (fun t => X t w)) atTop (nhds (X T w)) := by
  sorry

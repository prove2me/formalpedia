-- Prove2me | Theorems.hex_20.hex_89.Thm_Kyprianou_Ch10_Levy_positiveJumpPaths_mk
-- name    : Kyprianou.Ch10.Levy.positiveJumpPaths_mk
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T02:49:38.056214+00:00
-- url     : https://prove2.me/theorems/2089bbbd-d901-52aa-83b6-3548f5615632
-- title:
--   Assembly of PositiveJumpPaths from an everywhere-cadlag modification, modulo no-negative-jumps
-- statement:
--   Given an everywhere-cadlag modification $Y$ of a Levy process with measurable time slices and zero start, a left-limit function $L$ for $Y$, and the no-negative-jump inequality $y + L_t(\omega) \le y + Y_t(\omega)$ for every shifted path, there is a PositiveJumpPaths structure on the product space $\Omega_0 \times \mathbb{R}$ with path $y + Y_t(\omega)$, left limit $y + L_t(\omega)$, and law $x \mapsto P$ pushed forward along $\omega \mapsto (\omega, x)$. The no-negative-jump hypothesis is the interface to Block D (D4), which must deliver it; all other fields are assembled here. This is the repackaging assembly step of the Levy-Khintchine existence theorem for spectrally positive Levy processes in Kyprianou Chapter 10.
-- source:
--   Kyprianou (2006), Fluctuations of Levy Processes with Applications, Chapter 10; Ch10 Build 5 scope (SCOPE.md section 2, Block C), Levy-Khintchine existence.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Levy.positiveJumpPaths_mk
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {Y L : ℝ≥0 → Ω₀ → ℝ}
    (hYmeas : ∀ t, Measurable (Y t)) (hY0 : Y 0 = fun _ => 0)
    (hL : ∀ (ω : Ω₀) (t : ℝ≥0), 0 < t →
      Tendsto (fun s => Y s ω) (nhdsWithin t (Set.Iio t)) (nhds (L t ω)))
    (hNoNeg : ∀ (p : Ω₀ × ℝ) (t : ℝ≥0), 0 < t →
      p.2 + L t p.1 ≤ p.2 + Y t p.1) :
    ∃ Xp : Kyprianou.Ch10.Levy.PositiveJumpPaths (Ω₀ × ℝ),
      Xp.path = (fun t p => p.2 + Y t p.1) ∧
      Xp.leftLimit = (fun t p => p.2 + L t p.1) ∧
      Xp.law = (fun x => P.map fun ω => (ω, x)) := by
  sorry

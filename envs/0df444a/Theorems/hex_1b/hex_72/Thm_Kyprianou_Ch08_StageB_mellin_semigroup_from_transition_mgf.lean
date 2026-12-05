-- Prove2me | Theorems.hex_1b.hex_72.Thm_Kyprianou_Ch08_StageB_mellin_semigroup_from_transition_mgf
-- name    : Kyprianou.Ch08.StageB.mellin_semigroup_from_transition_mgf
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:33:28.808709+00:00
-- url     : https://prove2.me/theorems/1b72aa8b-439f-56dd-8864-05a5082ee857
-- title:
--   OU H eigenfunction from its transition moment formula
-- statement:
--   If a real transition Z from y has exponential moment exp(c v y + A(v) - A(c v)) at every positive v and the H weight is integrable at y, then the integrated H weight of Z is integrable and has expectation c to the power minus nu times H(y).
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Function
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.mellin_semigroup_from_transition_mgf {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (hZ : Measurable Z) (A : ℝ → ℝ) (hA : Measurable A)
    (c y ν : ℝ) (hc : 0 < c)
    (hIy : IntegrableOn (fun u : ℝ => Real.exp (u*y-A u) * u^(ν-1)) (Ioi 0))
    (hMGF : ∀ v : ℝ, 0 < v →
      Integrable (fun w => Real.exp (v*Z w)) P ∧
      (∫ w, Real.exp (v*Z w) ∂P) = Real.exp ((c*v)*y + A v - A (c*v))) :
    Integrable (fun w => ∫ v in Ioi (0 : ℝ), Real.exp (v*Z w-A v) * v^(ν-1)) P ∧
    (∫ w, (∫ v in Ioi (0 : ℝ), Real.exp (v*Z w-A v) * v^(ν-1) ∂volume) ∂P) =
      c^(-ν) * ∫ u in Ioi (0 : ℝ), Real.exp (u*y-A u) * u^(ν-1) := by sorry

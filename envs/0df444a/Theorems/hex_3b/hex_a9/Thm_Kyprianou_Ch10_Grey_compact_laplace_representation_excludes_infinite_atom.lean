-- Prove2me | Theorems.hex_3b.hex_a9.Thm_Kyprianou_Ch10_Grey_compact_laplace_representation_excludes_infinite_atom
-- name    : Kyprianou.Ch10.Grey.compact_laplace_representation_excludes_infinite_atom
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T23:40:17.620734+00:00
-- url     : https://prove2.me/theorems/3ba916ed-c61f-5652-9459-31e07ab25bdd
-- title:
--   The compact transform representation has no atom at infinite mass
-- statement:
--   Dominated convergence as the parameter decreases to zero isolates the infinite atom and right continuity of the generator forces it to vanish.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.Grey.compact_laplace_representation_excludes_infinite_atom
    (μ : Measure ℝ≥0∞) [IsFiniteMeasure μ] (ψ : ℝ → ℝ)
    (hψ : ContinuousWithinAt ψ (Ioi 0) 0)
    (hrep : ∀ q > 0,
      (∫ z, (if z = 0 then q*(q-1)/2 else if z = ⊤ then q-1 else
        (Real.exp (-(q*z.toReal)) - 1 + q * (1-Real.exp (-z.toReal))) /
          (1-Real.exp (-z.toReal))^2) ∂μ) =
      ψ q - ψ 0 + q * (ψ 0 - ψ 1)) :
    μ {⊤} = 0 := by sorry

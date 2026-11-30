-- Prove2me | Theorems.hex_1c.hex_29.Thm_NullConeGravity_cylinder_equivalence_of_matched_preparations
-- name    : NullConeGravity.cylinder_equivalence_of_matched_preparations
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T22:58:12.091519+00:00
-- url     : https://prove2.me/theorems/1c296929-144d-5862-b63f-bcf0e358ccd7
-- title:
--   Unitary transport from matched cylinder preparations in Appendix E.2
-- statement:
--   For dense linear preparation maps into two complete complex Hilbert spaces, suppose the cylinder matrix elements match at positive lengths and both short-cylinder actions recover the preparations. A unitary identifies the preparations and intertwines the cylinders. For two operators intertwined by this unitary, suprema of matching window expectations agree, including as extended nonnegative values.
-- source:
--   https://arxiv.org/html/2611.34924v1#A5.E14.1

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Data.ENNReal.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Topology.DenseEmbedding

open Filter
open scoped Topology

theorem NullConeGravity.cylinder_equivalence_of_matched_preparations {P HL HE : Type*} [AddCommGroup P] [Module ℂ P]
    [NormedAddCommGroup HL] [InnerProductSpace ℂ HL] [CompleteSpace HL]
    [NormedAddCommGroup HE] [InnerProductSpace ℂ HE] [CompleteSpace HE]
    (left : P →ₗ[ℂ] HL) (right : P →ₗ[ℂ] HE)
    (denseL : DenseRange left) (denseE : DenseRange right)
    (CL : ℝ → HL →L[ℂ] HL) (CE : ℝ → HE →L[ℂ] HE)
    (short : ℕ → ℝ) (positive : ∀ n, 0 < short n)
    (shortL : ∀ b, Tendsto (fun n => CL (short n) (left b)) atTop (𝓝 (left b)))
    (shortE : ∀ b, Tendsto (fun n => CE (short n) (right b)) atTop (𝓝 (right b)))
    (matching : ∀ s : ℝ, 0 < s → ∀ a b : P,
      inner ℂ (left a) (CL s (left b)) = inner ℂ (right a) (CE s (right b))) :
    ∃ V : HL ≃ₗᵢ[ℂ] HE,
      (∀ a, V (left a) = right a) ∧
      (∀ s : ℝ, 0 < s → ∀ x, V (CL s x) = CE s (V x)) ∧
      (∀ (e : ℕ → P) (A : HL →L[ℂ] HL) (B : HE →L[ℂ] HE),
        (∀ x, V (A x) = B (V x)) →
          (⨆ n, ENNReal.ofReal (inner ℂ (left (e n)) (A (left (e n)))).re) =
            (⨆ n, ENNReal.ofReal (inner ℂ (right (e n)) (B (right (e n)))).re)) := by
  sorry

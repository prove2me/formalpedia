-- Prove2me | solution 1 for convexOn_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T13:37:07.473782+00:00
-- url     : https://prove2.me/submissions/370e7b76-8698-4a5b-9868-76b6f0c107bb

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm



open MeasureTheory
open scoped ENNReal NNReal

attribute [simp] convex_empty
attribute [simp] convex_univ

set_option autoImplicit false

@[nontriviality]
theorem solution {𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E]
    [Subsingleton E] [AddCommMonoid β] [PartialOrder β] [SMul 𝕜 E] [Module 𝕜 β] (s : Set E)
    (f : E → β) : ConvexOn 𝕜 s f := by
  constructor
  · intro x hx y hy a b ha hb hab
    have h1 : a • x + b • y = x := Subsingleton.elim _ x
    rw [h1]
    exact hx
  · intro x hx y hy a b ha hb hab
    have h1 : a • x + b • y = x := Subsingleton.elim _ x
    have h2 : y = x := Subsingleton.elim y x
    rw [h1, h2, ← add_smul, hab, one_smul]


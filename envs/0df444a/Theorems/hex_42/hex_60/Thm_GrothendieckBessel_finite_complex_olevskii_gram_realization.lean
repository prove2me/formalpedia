-- Prove2me | Theorems.hex_42.hex_60.Thm_GrothendieckBessel_finite_complex_olevskii_gram_realization
-- name    : GrothendieckBessel.finite_complex_olevskii_gram_realization
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:37:29.805345+00:00
-- url     : https://prove2.me/theorems/426049d0-aa3c-57a6-bf9f-ae74705267ca
-- title:
--   Grothendieck Bessel: finite complex olevskii gram realization
-- statement:
--   Finite complex Olevskii Gram realization on `[0,1]`, proved from the finite
--   convex-decomposition development rather than assumed as an axiom.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/FiniteBlackBox.lean#L85-L109
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/FiniteBlackBox.lean#L85-L109

import Definitions.hex_f9.hex_b1.Def_Lean_Code_Conventions
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Definitions.hex_df.hex_83.Def_Lean_Code_ComplexReduction
import Definitions.hex_d9.hex_cc.Def_Lean_Code_StepFunctions
import Definitions.hex_35.hex_60.Def_Lean_Code_FiniteBlackBox
set_option autoImplicit true
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal
open GrothendieckBessel

theorem GrothendieckBessel.finite_complex_olevskii_gram_realization
    {F : Type*} [Fintype F] [Nonempty F]
    (h : F → F → ℂ)
    (hh : FiniteHermitianPositiveContraction h) :
    ∃ a : F → ℝ → ℂ,
      (∀ j, AEStronglyMeasurable (a j) (μOn unitInterval)) ∧
        (∀ j t, t ∈ unitInterval → ‖a j t‖ ≤ 1) ∧
          (∀ j k, l2InnerOn unitInterval (a j) (a k) = h j k) := by sorry

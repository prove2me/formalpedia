-- Prove2me | solution 1 for FullFormalization.hasFDerivAt_Hc_inner
-- status  : ACCEPTED   (prove)
-- author  : @Somehow
-- created : 2026-10-09T06:21:30.314757+00:00
-- url     : https://prove2.me/submissions/b73df5f5-4074-4639-80d9-dda1a168e66b

-- Generated from F:/20261008/FullFormalization\FullFormalization\LiftedHuber.lean (Phase 3-4): proof kept, declaration hoisted out
-- of its namespace as the top-level `theorem solution`, shorter
-- helpers pasted verbatim, imports rewritten to Def bundles and
-- Thm_ stubs.
/-
  FullFormalization.LiftedHuber

  Source sections 25-26: the *common extremal function* of Theorem B.

  Fix `d j = j (j+7) / 8` (4.1) and a unit vector `u`.  With

      c = 1 / (2 d_N + 1)                                           (25.1)
      H_c(t) = t^2/2  for |t| ≤ c,   c |t| - c^2/2  for |t| ≥ c     (25.2)

  the source defines

      f_N(z) = H_c(⟪u,z⟫ - 1) + (1/2) ‖z - ⟪u,z⟫ u‖²                (25.3)

  Section 26 then records:

  * (26.1) the orthogonal decomposition `z = t u + w`, `w ⊥ u`, along which
    `f_N(z) = H_c(t - 1) + (1/2)‖w‖²`;
  * (26.2) the unique minimiser `z* = u`, `f_N* = 0`, `‖z*‖ = 1`;
  * (26.3) the gradient `∇f_N(z) = clip(⟪u,z⟫-1, -c, c) u + (z - ⟪u,z⟫ u)`,
    whose two summands live in the orthogonal subspaces `span u` and `u^⊥` and
    are each 1-Lipschitz, whence `f_N` is convex, differentiable and globally
    1-smooth;
  * (26.4)-(26.6) the linear-branch formulas on `t ≤ 1 - c`.

  Everything below is proved, nothing is postulated.  The single genuinely
  analytic point is `hasDerivAt_Hc`: the Huber function is differentiable
  everywhere, including at the two kinks `t = ±c`, where the quadratic and
  linear branches paste together smoothly.  Those two points are handled by
  gluing the one-sided derivatives with `HasDerivWithinAt.union`.
-/

import Mathlib
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Definitions.hex_3d.hex_76.Def_Certificate
import Definitions.hex_ed.hex_bf.Def_Coefficients
import Definitions.hex_46.hex_ff.Def_FunctionClass
import Definitions.hex_e7.hex_6c.Def_LiftedHuber
import Theorems.hex_46.hex_96.Thm_FullFormalization_Hc_of_abs_le
import Theorems.hex_2a.hex_d9.Thm_FullFormalization_Hc_of_le_abs
import Theorems.hex_82.hex_9b.Thm_FullFormalization_clip_eq_max
import Theorems.hex_a0.hex_3c.Thm_FullFormalization_clip_le_left
import Theorems.hex_f2.hex_a6.Thm_FullFormalization_clip_neg
import Theorems.hex_16.hex_f3.Thm_FullFormalization_clip_pos
import Theorems.hex_a0.hex_02.Thm_FullFormalization_clip_self
import Theorems.hex_f6.hex_f1.Thm_FullFormalization_hasDerivAt_Hc

open scoped Gradient RealInnerProductSpace Topology
open Set
open InnerProductSpace

set_option linter.unusedSectionVars false

namespace FullFormalization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### The clipping map of (26.3) -/

















/-! ### The Huber function (25.2) -/













/-! ### Differentiability of the Huber function

The only non-elementary point is `|t| = c`, where the branch is a smooth paste
of `t²/2` and `c|t| - c²/2`: on `Iic c` the function agrees with `t²/2` near
`c`, on `Ici c` it agrees with `c t - c²/2`, and both one-sided derivatives at
`c` equal `c`.  The two one-sided statements are glued with
`HasDerivWithinAt.union`. -/







/-! ### Orthogonal decomposition in the direction `u` -/

















/-! ### The gradient of `H_c(⟪u,·⟫ - 1)` -/



/-! ### The gradient of `(1/2)‖z - ⟪u,z⟫ u‖²` -/



/-! ### The lifted Huber function (25.3) -/











/-! ### The gradient (26.3) -/







/-! ### Convexity, via monotonicity of the gradient -/







/-! ### The gradient is globally 1-Lipschitz

The first summand of (26.3) lies in `span u`, the second in `u^⊥`; the two
components of `a - b` decompose the same way, so Pythagoras reduces the claim to
the 1-Lipschitzness of the clipping. -/



/-! ### The minimum of the lifted Huber function (26.2) -/







/-! ### The linear branch (26.4)-(26.6) -/





/-! ### The source's cutoff, and the specialization to `liftedHuber` -/





























end FullFormalization

open FullFormalization

open scoped Gradient RealInnerProductSpace Topology
open Set
open InnerProductSpace
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

open FullFormalization in
theorem solution (c : ℝ) (hc : 0 < c) (u z : E) :
    HasFDerivAt (fun y : E => Hc c (⟪u, y⟫ - 1))
      (toDual ℝ E ((clip (⟪u, z⟫ - 1) (-c) c) • u)) z := by
  have hg : HasFDerivAt (Hc c)
      (ContinuousLinearMap.toSpanSingleton ℝ (clip (⟪u, z⟫ - 1) (-c) c)) (⟪u, z⟫ - 1) :=
    (hasDerivAt_Hc c hc (⟪u, z⟫ - 1)).hasFDerivAt
  have hf : HasFDerivAt (fun y : E => ⟪u, y⟫ - 1) (innerSL ℝ u) z := by
    have hf1 : HasFDerivAt (⇑(innerSL ℝ u)) (innerSL ℝ u) z := (innerSL ℝ u).hasFDerivAt
    have hf2 : HasFDerivAt (fun y : E => ⇑(innerSL ℝ u) y - 1) (innerSL ℝ u) z :=
      hf1.sub_const 1
    have hcoe : (fun y : E => ⟪u, y⟫ - 1) = fun y : E => ⇑(innerSL ℝ u) y - 1 := by
      funext y
      rw [innerSL_apply_apply]
    rw [hcoe]
    exact hf2
  have hcomp : HasFDerivAt (Hc c ∘ fun y : E => ⟪u, y⟫ - 1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (clip (⟪u, z⟫ - 1) (-c) c)).comp
        (innerSL ℝ u)) z :=
    HasFDerivAt.comp z hg hf
  have hclm : (ContinuousLinearMap.toSpanSingleton ℝ (clip (⟪u, z⟫ - 1) (-c) c)).comp
      (innerSL ℝ u) = toDual ℝ E ((clip (⟪u, z⟫ - 1) (-c) c) • u) := by
    ext y
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      toDual_apply_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    ring
  rw [hclm] at hcomp
  exact hcomp

-- Prove2me | solution 1 for FullFormalization.huber_final_value
-- status  : ACCEPTED   (prove)
-- author  : @Somehow
-- created : 2026-10-09T06:45:56.789997+00:00
-- url     : https://prove2.me/submissions/e504925c-74cc-4271-b9c9-65346b26359a

-- Generated from F:/20261008/FullFormalization\FullFormalization\Huber1D.lean (Phase 3-4): proof kept, declaration hoisted out
-- of its namespace as the top-level `theorem solution`, shorter
-- helpers pasted verbatim, imports rewritten to Def bundles and
-- Thm_ stubs.
/-
  FullFormalization.Huber1D

  Source: `auditable_full_proof_nag_and_five_algorithm_cn.md`, section 20
  (「定理 A 的 matching lower bound」, lines 1817-2046).

  The source fixes `L = 1`, `x⋆ = 0`, `x₀ = R > 0`, sets

      c = R / (2 d_N + 1)                                    (20.1)

  and defines the one-dimensional Huber function

      f x = x²/2            if |x| ≤ c
      f x = c |x| - c²/2    if |x| ≥ c                       (20.2)

  It then states (lines 1853-1858) that `f` is convex, differentiable, has a
  globally 1-Lipschitz gradient and has `0` as its unique minimizer, and proves
  the NAG trajectory identity

      x_j = R - d_j c                                        (20.3)

  together with the observation that the whole trajectory stays in the positive
  linear branch (`x_j ≥ c` for `j ≤ N`, source 20.2), whence

      (f(x_N) - f⋆) / R² = 2 / (N² + 7 N + 4)                (20.4)

  i.e. exactly `tau N` of `FullFormalization.Coefficients`.  This is the
  matching lower bound: the upper bound (19.1) is attained.

  ## Representation choices

  * The constant `c` is called `huberC` here: `d` is the coefficient sequence of
    `FullFormalization.Coefficients`, and `c` is used as a bound variable
    throughout the project, so a global `c` would be confusing.

  * `huber c : ℝ → ℝ` is stated for an arbitrary `c`; every property below
    carries the hypothesis `0 ≤ c` (or `0 < c`) that the source's `c`, being a
    quotient by the positive `2 d_N + 1`, always satisfies.

  * The gradient of `huber c` is the clipping `huberClamp c x = max (-c) (min c x)`
    of `x` to `[-c, c]`.  Its 1-Lipschitz property is `huberClamp_lipschitz`;
    it is monotone, which is how convexity of `huber c` is obtained (through
    `MonotoneOn.convexOn_of_deriv`).  Differentiability is proved by gluing the
    two branches at the kinks `±c`, where the one-sided derivatives agree.

  * **Index range of (20.3).**  The source writes `x_j = R - d_j c` for the
    iterates of the method.  The induction only ever queries `x_0, …, x_N`
    (the method stops at `x_N`), and it uses the branch hypothesis `x_j ≥ c`,
    which is *false* for `j > N`.  Accordingly `huber_traj` below is stated for
    `j ≤ N`, which is exactly the range on which (20.3) is true.  (For `N = 1`,
    `R = 1` one gets `c = 1/3`, `x_3 = -2/15` while `R - d_3 c = -1/4`: the
    unrestricted statement is false.)
-/

import Mathlib
import Definitions.hex_ed.hex_bf.Def_Coefficients
import Definitions.hex_46.hex_ff.Def_FunctionClass
import Definitions.hex_1b.hex_e5.Def_Huber1D
import Definitions.hex_6a.hex_9f.Def_RationalNAG
import Theorems.hex_48.hex_37.Thm_FullFormalization_d_mono
import Theorems.hex_8e.hex_08.Thm_FullFormalization_d_nonneg
import Theorems.hex_d0.hex_a9.Thm_FullFormalization_d_one
import Theorems.hex_ed.hex_dc.Thm_FullFormalization_d_sub_pred
import Theorems.hex_46.hex_e6.Thm_FullFormalization_d_succ_sub
import Theorems.hex_16.hex_fd.Thm_FullFormalization_d_zero
import Theorems.hex_a7.hex_77.Thm_FullFormalization_deriv_huber
import Theorems.hex_7f.hex_10.Thm_FullFormalization_hasDerivAt_huber
import Theorems.hex_c2.hex_53.Thm_FullFormalization_hasDerivAt_huber_pos
import Theorems.hex_26.hex_40.Thm_FullFormalization_hasDerivAt_linear
import Theorems.hex_c0.hex_5a.Thm_FullFormalization_hasDerivAt_neglinear
import Theorems.hex_be.hex_94.Thm_FullFormalization_hasDerivAt_sq_div_two
import Theorems.hex_95.hex_20.Thm_FullFormalization_huberC_le_traj
import Theorems.hex_fa.hex_4d.Thm_FullFormalization_huberC_mul
import Theorems.hex_13.hex_8d.Thm_FullFormalization_huberC_pos
import Theorems.hex_7e.hex_29.Thm_FullFormalization_huberC_sq
import Theorems.hex_a4.hex_7c.Thm_FullFormalization_huberC_sub
import Theorems.hex_92.hex_f4.Thm_FullFormalization_huberClamp_of_abs_lt
import Theorems.hex_02.hex_26.Thm_FullFormalization_huberClamp_of_c_le
import Theorems.hex_cf.hex_c3.Thm_FullFormalization_huberClamp_of_le_neg
import Theorems.hex_b7.hex_38.Thm_FullFormalization_huberE_succ
import Theorems.hex_d3.hex_dc.Thm_FullFormalization_huberE_zero
import Theorems.hex_fa.hex_55.Thm_FullFormalization_huber_algebra
import Theorems.hex_35.hex_0e.Thm_FullFormalization_huber_in_linear_region
import Theorems.hex_07.hex_58.Thm_FullFormalization_huber_of_abs_le
import Theorems.hex_07.hex_94.Thm_FullFormalization_huber_of_c_le
import Theorems.hex_db.hex_fb.Thm_FullFormalization_huber_of_le_neg
import Theorems.hex_1c.hex_34.Thm_FullFormalization_huber_traj
import Theorems.hex_c5.hex_97.Thm_FullFormalization_huber_traj_pair
import Theorems.hex_99.hex_86.Thm_FullFormalization_huber_zero
import Theorems.hex_6d.hex_cf.Thm_FullFormalization_huber_zero_fun
import Theorems.hex_d1.hex_c3.Thm_FullFormalization_mom_zero
import Theorems.hex_68.hex_d3.Thm_FullFormalization_nagX_succ
import Theorems.hex_a9.hex_e5.Thm_FullFormalization_nagX_succ_prime
import Theorems.hex_2e.hex_7f.Thm_FullFormalization_nagY_succ
import Theorems.hex_44.hex_4a.Thm_FullFormalization_nagY_succ_one
import Theorems.hex_f8.hex_79.Thm_FullFormalization_tau_eq_inv
import Theorems.hex_de.hex_0c.Thm_FullFormalization_two_d_add_one

open scoped Gradient RealInnerProductSpace
open Set
set_option linter.unusedSectionVars false

namespace FullFormalization

/-! ## Section 20.0: the Huber function -/









/-! ## Elementary values of `huber`, `huberClamp` and the coefficients -/

































/-! ## Elementary derivatives of the two branches -/







/-! ## Section 20, lines 1853-1858: the analytic properties of `huber`

The derivative is computed by gluing the two branches at the two kinks `±c`;
the one-sided derivatives agree there (both are `±c`), so the gluing goes
through `HasDerivWithinAt.union`. -/

















/-! ## Source line 1857-1858: `0` is the unique minimizer -/






/-! ## Section 20.1-20.2: the NAG trajectory -/







/-! ## Section 20.3: the attained value (20.4) -/







/-! ## Theorem A, lower bound: the Huber function attains the bound -/



end FullFormalization

open FullFormalization

open scoped Gradient RealInnerProductSpace
open Set
set_option linter.unusedSectionVars false

open FullFormalization in

theorem solution (N : ℕ) {R : ℝ} (hR : 0 < R) :
    (huber (huberC N R) (nagX (huber (huberC N R)) 1 R N) - huber (huberC N R) 0)
        / R ^ 2 = tau N := by
  have hc : 0 < huberC N R := huberC_pos hR
  have hcle : 0 ≤ huberC N R := hc.le
  have hval : huber (huberC N R) (nagX (huber (huberC N R)) 1 R N)
      = (d N + 1 / 2) * huberC N R ^ 2 := by
    rw [huber_of_c_le hcle (huber_in_linear_region N hR le_rfl),
      huber_traj N hR N le_rfl, huberC_sub N R]
    ring
  have hD0 : (2 * (d N) + 1 : ℝ) ≠ 0 := by have := d_nonneg N; intro hh; linarith
  have hc0 : huberC N R ≠ 0 := ne_of_gt hc
  rw [hval, huber_zero hcle, sub_zero, tau_eq_inv, huberC_sq N R,
    show d N + 1 / 2 = (2 * d N + 1) / 2 by ring]
  exact huber_algebra hD0 hc0

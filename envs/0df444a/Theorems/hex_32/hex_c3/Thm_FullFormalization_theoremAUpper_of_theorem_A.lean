-- Prove2me | Theorems.hex_32.hex_c3.Thm_FullFormalization_theoremAUpper_of_theorem_A
-- name    : FullFormalization.theoremAUpper_of_theorem_A
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-09T07:41:29.467987+00:00
-- url     : https://prove2.me/theorems/32c3effd-c5cc-4c23-9d5e-487783c776e8
-- title:
--   Theorem A's upper bound in portfolio vocabulary
-- statement:
--   `TheoremAUpper N E` is the portfolio form of Theorem A's upper bound: for every admissible instance on $E$ with $L>0$ and $R>0$, the rational-NAG loss is at most $\tau_N$,
--   $$\frac{f(x_{\text{NAG}}) - f^\star}{LR^2} \le \tau_N, \qquad \tau_N = \frac{2}{N^2+7N+4},$$
--   where $x_{\text{NAG}} = \mathrm{nagX}\ f\ L\ x_{\text{init}}\ N$ is the declared rational-NAG output and $f^\star$ the minimiser. It is exactly Theorem A's conclusion divided by the positive factor $LR^2$, which is the definition of the normalised loss $q_{\mathrm{NAG},N}$.
-- source:
--   《有理动量 Nesterov 紧界与半径归一化五算法共同最坏情形 — 可审计完整证明稿》 (manuscript, 2026-10-08), §17-§20 (Theorem A) and §22, eq. (22.1); Lean: FullFormalization.MainResults lines 32-51

-- Generated from F:/20261008/FullFormalization\FullFormalization\MainResults.lean (Phase 3): skeleton subtraction, proof cut at
-- valStart (Stage 2), docstring stripped, declaration hoisted to top
-- level with its fully dotted name; body is `:= by sorry`.
/-
  FullFormalization.MainResults

  Assembles the two headline results of the source document from the files that
  prove their halves, with **no hypothesis left standing in for a theorem**.

    * Theorem A — `auditable_full_proof_nag_and_five_algorithm_cn.md`, §17-§20:
      `TheoremA.theorem_A_upper`, `TheoremA.theorem_A_sup`;
    * Theorem B — §21-§32: `TheoremB.theoremB`, which up to now carried
      `TheoremAUpper N (GridSpace N)` as an explicit hypothesis because
      `TheoremA.lean` did not yet exist.

  This file supplies that hypothesis from `TheoremA.theorem_A_upper` and
  restates Theorem B without it.  Nothing is weakened: `TheoremAUpper` was
  always exactly the statement of Theorem A in the vocabulary of the portfolio
  file, and `TheoremB.theoremB`'s own docstring says so.
-/

import Mathlib
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Definitions.hex_3d.hex_76.Def_Certificate
import Definitions.hex_ed.hex_bf.Def_Coefficients
import Definitions.hex_1c.hex_2b.Def_CommonExtremizer
import Definitions.hex_46.hex_ff.Def_FunctionClass
import Definitions.hex_0f.hex_a1.Def_GradientStrategies
import Definitions.hex_06.hex_d0.Def_GridRefine
import Definitions.hex_fb.hex_92.Def_HiddenDirection
import Definitions.hex_1b.hex_e5.Def_Huber1D
import Definitions.hex_e7.hex_6c.Def_LiftedHuber
import Definitions.hex_5c.hex_18.Def_NAGUpperBound
import Definitions.hex_04.hex_e0.Def_PortfolioDefinitions
import Definitions.hex_1a.hex_87.Def_Positivity
import Definitions.hex_68.hex_51.Def_RandomSearch
import Definitions.hex_6a.hex_9f.Def_RationalNAG
import Definitions.hex_27.hex_ab.Def_Scaling
import Definitions.hex_3a.hex_b9.Def_TheoremA
import Definitions.hex_89.hex_37.Def_TheoremB
import Theorems.hex_99.hex_83.Thm_FullFormalization_D_diff
import Theorems.hex_6b.hex_ce.Thm_FullFormalization_D_diff_prime
import Theorems.hex_d4.hex_7e.Thm_FullFormalization_D_ne_zero
import Theorems.hex_3c.hex_f6.Thm_FullFormalization_D_pos
import Theorems.hex_01.hex_95.Thm_FullFormalization_D_succ
import Theorems.hex_13.hex_78.Thm_FullFormalization_D_zero_capital
import Theorems.hex_90.hex_a7.Thm_FullFormalization_H_last_eq_d
import Theorems.hex_7e.hex_18.Thm_FullFormalization_H_last_eq_d_prime
import Theorems.hex_ba.hex_70.Thm_FullFormalization_H_pos_capital
import Theorems.hex_97.hex_68.Thm_FullFormalization_H_sub_H_pred
import Theorems.hex_f2.hex_0d.Thm_FullFormalization_H_sub_H_pred_prime
import Theorems.hex_8d.hex_fe.Thm_FullFormalization_H_zero
import Theorems.hex_cf.hex_92.Thm_FullFormalization_Ival_nonneg
import Theorems.hex_bd.hex_a9.Thm_FullFormalization_Pbeta_pos
import Theorems.hex_57.hex_49.Thm_FullFormalization_Qbeta_pos
import Theorems.hex_7d.hex_60.Thm_FullFormalization_a_eq
import Theorems.hex_ca.hex_7b.Thm_FullFormalization_a_last
import Theorems.hex_27.hex_5e.Thm_FullFormalization_a_pos
import Theorems.hex_24.hex_fe.Thm_FullFormalization_alpha_pos
import Theorems.hex_17.hex_89.Thm_FullFormalization_b_eq
import Theorems.hex_0b.hex_99.Thm_FullFormalization_b_last_eq
import Theorems.hex_d2.hex_89.Thm_FullFormalization_b_pos
import Theorems.hex_87.hex_63.Thm_FullFormalization_b_zero
import Theorems.hex_33.hex_84.Thm_FullFormalization_betaT_eq
import Theorems.hex_d0.hex_95.Thm_FullFormalization_betaT_num_shift
import Theorems.hex_89.hex_fa.Thm_FullFormalization_betaT_pos
import Theorems.hex_84.hex_2b.Thm_FullFormalization_beta_eq_P
import Theorems.hex_b3.hex_00.Thm_FullFormalization_beta_pos
import Theorems.hex_5b.hex_6e.Thm_FullFormalization_boundary_N_eq_one
import Theorems.hex_52.hex_b9.Thm_FullFormalization_boundary_bound
import Theorems.hex_4c.hex_41.Thm_FullFormalization_comp_smul_one
import Theorems.hex_05.hex_fc.Thm_FullFormalization_convexOn_le_gradient
import Theorems.hex_48.hex_37.Thm_FullFormalization_d_mono
import Theorems.hex_8e.hex_08.Thm_FullFormalization_d_nonneg
import Theorems.hex_d0.hex_a9.Thm_FullFormalization_d_one
import Theorems.hex_ed.hex_dc.Thm_FullFormalization_d_sub_pred
import Theorems.hex_46.hex_e6.Thm_FullFormalization_d_succ_sub
import Theorems.hex_16.hex_fd.Thm_FullFormalization_d_zero
import Theorems.hex_74.hex_6b.Thm_FullFormalization_descent_lemma
import Theorems.hex_f1.hex_df.Thm_FullFormalization_differentiable_inner_const
import Theorems.hex_64.hex_ae.Thm_FullFormalization_differentiable_scaled
import Theorems.hex_df.hex_d6.Thm_FullFormalization_endpoint_identity
import Theorems.hex_53.hex_e9.Thm_FullFormalization_gradient_add_const
import Theorems.hex_1a.hex_a1.Thm_FullFormalization_gradient_congr
import Theorems.hex_18.hex_2a.Thm_FullFormalization_gradient_const_add
import Theorems.hex_47.hex_94.Thm_FullFormalization_gradient_inner_const
import Theorems.hex_69.hex_e0.Thm_FullFormalization_gradient_normalized
import Theorems.hex_df.hex_3a.Thm_FullFormalization_gradient_scaled
import Theorems.hex_52.hex_f7.Thm_FullFormalization_gradient_sub
import Theorems.hex_3a.hex_d8.Thm_FullFormalization_gradient_sub_inner
import Theorems.hex_c0.hex_b8.Thm_FullFormalization_h_at_N
import Theorems.hex_90.hex_2d.Thm_FullFormalization_h_last
import Theorems.hex_a8.hex_3d.Thm_FullFormalization_h_last_prime
import Theorems.hex_45.hex_bd.Thm_FullFormalization_h_pos
import Theorems.hex_6d.hex_5b.Thm_FullFormalization_h_rec
import Theorems.hex_66.hex_ec.Thm_FullFormalization_hasFDerivAt_scaledArg
import Theorems.hex_e7.hex_a7.Thm_FullFormalization_initial_identity
import Theorems.hex_d8.hex_7a.Thm_FullFormalization_interior_identity
import Theorems.hex_d1.hex_c3.Thm_FullFormalization_mom_zero
import Theorems.hex_68.hex_d3.Thm_FullFormalization_nagX_succ
import Theorems.hex_a9.hex_e5.Thm_FullFormalization_nagX_succ_prime
import Theorems.hex_c8.hex_0b.Thm_FullFormalization_nagX_zero
import Theorems.hex_2e.hex_7f.Thm_FullFormalization_nagY_succ
import Theorems.hex_44.hex_4a.Thm_FullFormalization_nagY_succ_one
import Theorems.hex_3e.hex_57.Thm_FullFormalization_nagY_zero
import Theorems.hex_ce.hex_0b.Thm_FullFormalization_nag_upper_bound_normalized
import Theorems.hex_cf.hex_95.Thm_FullFormalization_scaledArg_add_smul
import Theorems.hex_d9.hex_65.Thm_FullFormalization_scaledArg_apply
import Theorems.hex_f8.hex_5c.Thm_FullFormalization_scaled_apply
import Theorems.hex_f8.hex_79.Thm_FullFormalization_tau_eq_inv
import Theorems.hex_fa.hex_3d.Thm_FullFormalization_tau_one
import Theorems.hex_96.hex_bb.Thm_FullFormalization_tau_pos
import Theorems.hex_28.hex_5b.Thm_FullFormalization_telescope
import Theorems.hex_38.hex_30.Thm_FullFormalization_terminal_identity
import Theorems.hex_d1.hex_6a.Thm_FullFormalization_theorem_A_upper
import Theorems.hex_53.hex_e0.Thm_FullFormalization_toDual_smul_real
import Theorems.hex_de.hex_0c.Thm_FullFormalization_two_d_add_one

open scoped Gradient RealInnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace FullFormalization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]







end FullFormalization

open FullFormalization

open scoped Gradient RealInnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

theorem FullFormalization.theoremAUpper_of_theorem_A (N : ℕ) (hN : 1 ≤ N) : TheoremAUpper N E := by sorry

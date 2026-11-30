-- Prove2me | Theorems.hex_07.hex_a5.Thm_FullFormalization_exists_extremizer
-- name    : FullFormalization.exists_extremizer
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-09T07:49:49.179176+00:00
-- url     : https://prove2.me/theorems/07a5d413-0669-41ec-b80b-c0c548628edb
-- title:
--   Existence of a common extremizer attaining the portfolio value $\tau_N$
-- statement:
--   For every $N \ge 1$ and every predetermined finite query list $q : \mathrm{Fin}\ N \to \mathbb{R}^{2N+1}$ there is a unit vector $u$, the hidden direction of Lemma 24.1, such that the five-algorithm portfolio loss on the common extremal function $f_N$ equals $\tau_N$ exactly:
--   $$ S_N(f_N) \;=\; \min_{A \in \{\mathrm{gd},\ \mathrm{halfGD},\ \mathrm{nag},\ \mathrm{rand},\ \mathrm{grid}\}} q_{A,N}(f_N) \;=\; \tau_N \;=\; \frac{2}{N^{2}+7N+4}. $$
--   Here $f_N$ is the lifted Huber function of (25.3) built from $u$, the normalised loss is $q_{A,N}(f) = (f(x_{\mathrm{out},A}) - f_\star)/(LR^{2})$ with $L = R = 1$ and $f_\star = f_N(u) = 0$, the five output points are supplied by the portfolio's output map, and $\tau_N$ is the source's target constant. Combined with the universal upper bound $S_N(f) \le \tau_N$ of (22.1), this yields $\sup_f S_N(f) = \tau_N$.
-- source:
--   《有理动量 Nesterov 紧界与半径归一化五算法共同最坏情形 — 可审计完整证明稿》 (manuscript, 2026-10-08), §31, eq. (31.1), with (27.2), (28.1)–(28.2), (30.2); Lean: FullFormalization.CommonExtremizer lines 778–786

-- Generated from F:/20261008/FullFormalization\FullFormalization\CommonExtremizer.lean (Phase 3): skeleton subtraction, proof cut at
-- valStart (Stage 2), docstring stripped, declaration hoisted to top
-- level with its fully dotted name; body is `:= by sorry`.
/-
  FullFormalization.CommonExtremizer

  Source: `auditable_full_proof_nag_and_five_algorithm_cn.md`, sections 27-31:
  the common extremizer that gives the lower bound of Theorem B.

  The setting is section 23: `L = 1`, `R = 1`, `x_init = 0`, and the ambient
  space is `EuclideanSpace ℝ (Fin D)` with `D = 2N+1`.  Section 24 produces the
  unit *hidden direction* `u` (first `N` coordinates zero, orthogonal to every
  predetermined random-search query), and sections 25-26 build the extremal
  function

      f_N(z) = H_c(⟪u,z⟫ - 1) + (1/2)‖z - ⟪u,z⟫ u‖²,   c = 1/(2 d_N + 1),

  which is convex, differentiable, globally 1-smooth, with unique minimiser `u`
  and `f_N(u) = 0` (`LiftedHuber.lean`).  This file runs the five strategies on
  that one function:

  * (27) the rational-NAG iterates are `x_k = d_k c u` for `k ≤ N`, all in the
    Huber linear region `⟪u,x_k⟫ = d_k c ≤ d_N c < 1 - c`, and
    `q_{NAG,N}(f_N) = 1/(2(2 d_N+1)) = tau_N` — the *upper* bound is attained;
  * (28) GD with step `1/L = 1` outputs `N c u`, and
    `q_{GD,N} - tau_N = (d_N - N)/(2 d_N+1)²  ≥ 0`; half-GD outputs `(Nc/2) u`
    with `q_{halfGD,N} - tau_N = (d_N - N/2)/(2 d_N+1)² ≥ 0`;
  * (29) every fixed-seed query lies in `u^⊥`, so `f_N(q_i) = B_N + ½‖q_i‖² ≥ B_N`;
    the output is one of the queries, so `q_{rand,N} ≥ B_N > tau_N`;
  * (30) every grid-then-refine query touches only the first `N` coordinates,
    hence lies in `u^⊥`; `f_N(z) = B_N + ½‖z‖²` there, so the origin stays the
    incumbent through both phases — the decision logic is *proved*, not assumed —
    and `q_{grid,N} = B_N > tau_N`;
  * (31) the minimum of the five losses is therefore exactly `tau_N`: the
    portfolio value coincides with the NAG value on this single function.

  Everything is proved for an arbitrary unit `u` with vanishing first `N`
  coordinates and an arbitrary orthogonal query list, so the construction is
  uniform in `u`; `exists_extremizer` then produces such a `u` from
  `HiddenDirection.exists_unit_hidden_direction`, and `theoremB_sup_eq_tau`
  turns the result into the `sup = tau_N` statement given the universal upper
  bound of section 22 as a hypothesis.

  Nothing is postulated: no `sorry`, `admit`, `axiom` or `unsafe`.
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
import Definitions.hex_e7.hex_6c.Def_LiftedHuber
import Definitions.hex_04.hex_e0.Def_PortfolioDefinitions
import Definitions.hex_68.hex_51.Def_RandomSearch
import Definitions.hex_6a.hex_9f.Def_RationalNAG
import Theorems.hex_1f.hex_a4.Thm_FullFormalization_BN_sub_tau
import Theorems.hex_05.hex_b6.Thm_FullFormalization_BN_sub_tau_pos
import Theorems.hex_6d.hex_e9.Thm_FullFormalization_GD_out_eq
import Theorems.hex_2d.hex_a5.Thm_FullFormalization_GD_point_succ
import Theorems.hex_25.hex_a4.Thm_FullFormalization_GD_point_zero
import Theorems.hex_12.hex_42.Thm_FullFormalization_GD_step_eq
import Theorems.hex_46.hex_96.Thm_FullFormalization_Hc_of_abs_le
import Theorems.hex_2a.hex_d9.Thm_FullFormalization_Hc_of_le_abs
import Theorems.hex_8c.hex_bd.Thm_FullFormalization_Hc_zero
import Theorems.hex_ab.hex_bb.Thm_FullFormalization_RandomSearch_ofFn_eq_nil_iff
import Theorems.hex_cf.hex_f2.Thm_FullFormalization_RandomSearch_out_eq_of_run
import Theorems.hex_fa.hex_4a.Thm_FullFormalization_RandomSearch_out_mem
import Theorems.hex_e3.hex_7e.Thm_FullFormalization_RandomSearch_run_eq_none_iff
import Theorems.hex_70.hex_2a.Thm_FullFormalization_RandomSearch_run_eq_some_of_pos
import Theorems.hex_9a.hex_63.Thm_FullFormalization_SNOf_le
import Theorems.hex_a5.hex_26.Thm_FullFormalization_SN_le
import Theorems.hex_ab.hex_0c.Thm_FullFormalization_axisVecOf_apply
import Theorems.hex_7e.hex_5b.Thm_FullFormalization_axisVecOf_apply_eq_zero
import Theorems.hex_e7.hex_59.Thm_FullFormalization_axisVecOf_of_lt
import Theorems.hex_4f.hex_23.Thm_FullFormalization_axisVec_apply
import Theorems.hex_2b.hex_9a.Thm_FullFormalization_bestOf_cons
import Theorems.hex_02.hex_a3.Thm_FullFormalization_bestOf_eq_none_iff
import Theorems.hex_7b.hex_db.Thm_FullFormalization_bestOf_mem
import Theorems.hex_82.hex_9b.Thm_FullFormalization_clip_eq_max
import Theorems.hex_a0.hex_3c.Thm_FullFormalization_clip_le_left
import Theorems.hex_f2.hex_a6.Thm_FullFormalization_clip_neg
import Theorems.hex_16.hex_f3.Thm_FullFormalization_clip_pos
import Theorems.hex_a0.hex_02.Thm_FullFormalization_clip_self
import Theorems.hex_48.hex_37.Thm_FullFormalization_d_mono
import Theorems.hex_c6.hex_2e.Thm_FullFormalization_d_mul_c_le
import Theorems.hex_8e.hex_08.Thm_FullFormalization_d_nonneg
import Theorems.hex_d0.hex_a9.Thm_FullFormalization_d_one
import Theorems.hex_53.hex_82.Thm_FullFormalization_d_sub_half_nat
import Theorems.hex_b7.hex_f2.Thm_FullFormalization_d_sub_nat
import Theorems.hex_e8.hex_38.Thm_FullFormalization_d_succ_eq_nagE
import Theorems.hex_46.hex_e6.Thm_FullFormalization_d_succ_sub
import Theorems.hex_16.hex_fd.Thm_FullFormalization_d_zero
import Theorems.hex_87.hex_43.Thm_FullFormalization_descentPoint_succ
import Theorems.hex_2e.hex_5e.Thm_FullFormalization_exists_hidden_direction
import Theorems.hex_d0.hex_71.Thm_FullFormalization_exists_nonzero_orthogonal_of_finrank_succ
import Theorems.hex_df.hex_3d.Thm_FullFormalization_exists_unit_hidden_direction
import Theorems.hex_39.hex_be.Thm_FullFormalization_finrank_vanishingFirstBlock
import Theorems.hex_51.hex_6a.Thm_FullFormalization_firstBlockProj_surjective
import Theorems.hex_c8.hex_a3.Thm_FullFormalization_foldl_bestStep_mem
import Theorems.hex_10.hex_9c.Thm_FullFormalization_foldl_bestStep_some
import Theorems.hex_8a.hex_c6.Thm_FullFormalization_foldl_incumbent_zero
import Theorems.hex_75.hex_c6.Thm_FullFormalization_gd_loss_ge
import Theorems.hex_9a.hex_7b.Thm_FullFormalization_gd_loss_sub
import Theorems.hex_41.hex_9f.Thm_FullFormalization_gd_out
import Theorems.hex_b5.hex_84.Thm_FullFormalization_gd_trajectory
import Theorems.hex_65.hex_14.Thm_FullFormalization_gradient_liftedHuberWith
import Theorems.hex_88.hex_f1.Thm_FullFormalization_gradient_liftedHuberWith_line
import Theorems.hex_44.hex_e2.Thm_FullFormalization_gradient_liftedHuber_line
import Theorems.hex_8a.hex_75.Thm_FullFormalization_grid_loss_eq
import Theorems.hex_e1.hex_f8.Thm_FullFormalization_grid_out_eq_zero
import Theorems.hex_96.hex_34.Thm_FullFormalization_halfGD_out_eq
import Theorems.hex_90.hex_98.Thm_FullFormalization_halfGD_point_step_eq
import Theorems.hex_a6.hex_ff.Thm_FullFormalization_halfGD_point_succ
import Theorems.hex_54.hex_66.Thm_FullFormalization_halfGD_point_zero
import Theorems.hex_ab.hex_30.Thm_FullFormalization_halfGD_step_eq
import Theorems.hex_a2.hex_39.Thm_FullFormalization_halfgd_loss_ge
import Theorems.hex_82.hex_a6.Thm_FullFormalization_halfgd_loss_sub
import Theorems.hex_f4.hex_b0.Thm_FullFormalization_halfgd_out
import Theorems.hex_13.hex_bb.Thm_FullFormalization_halfgd_trajectory
import Theorems.hex_f6.hex_f1.Thm_FullFormalization_hasDerivAt_Hc
import Theorems.hex_fb.hex_fb.Thm_FullFormalization_hasFDerivAt_Hc_inner
import Theorems.hex_da.hex_da.Thm_FullFormalization_hasFDerivAt_half_norm_sq
import Theorems.hex_b2.hex_70.Thm_FullFormalization_hasFDerivAt_liftedHuberWith
import Theorems.hex_9c.hex_dd.Thm_FullFormalization_hasFDerivAt_orthProj
import Theorems.hex_00.hex_e8.Thm_FullFormalization_hasFirstSupport_probeAt
import Theorems.hex_ac.hex_46.Thm_FullFormalization_hasFirstSupport_refineCandidate
import Theorems.hex_7b.hex_01.Thm_FullFormalization_hasFirstSupport_zero
import Theorems.hex_99.hex_8d.Thm_FullFormalization_inner_eq_zero_of_hasFirstSupport
import Theorems.hex_cd.hex_e7.Thm_FullFormalization_inner_orthProj
import Theorems.hex_9e.hex_d9.Thm_FullFormalization_inner_orthProj_left
import Theorems.hex_50.hex_08.Thm_FullFormalization_inner_u_self
import Theorems.hex_27.hex_24.Thm_FullFormalization_le_SN
import Theorems.hex_12.hex_be.Thm_FullFormalization_le_SNOf
import Theorems.hex_22.hex_8c.Thm_FullFormalization_le_d
import Theorems.hex_3a.hex_b5.Thm_FullFormalization_le_gridDim
import Theorems.hex_08.hex_5b.Thm_FullFormalization_liftedHuberWith_line
import Theorems.hex_f6.hex_39.Thm_FullFormalization_liftedHuberWith_self
import Theorems.hex_e0.hex_b1.Thm_FullFormalization_liftedHuber_c_le_one
import Theorems.hex_48.hex_8d.Thm_FullFormalization_liftedHuber_c_pos
import Theorems.hex_1e.hex_06.Thm_FullFormalization_liftedHuber_eq
import Theorems.hex_76.hex_00.Thm_FullFormalization_liftedHuber_eq_BN_of_hasFirstSupport
import Theorems.hex_50.hex_a4.Thm_FullFormalization_liftedHuber_eq_BN_of_inner_zero
import Theorems.hex_2a.hex_10.Thm_FullFormalization_liftedHuber_ge_BN_of_inner_zero
import Theorems.hex_9a.hex_ff.Thm_FullFormalization_liftedHuber_line
import Theorems.hex_8c.hex_95.Thm_FullFormalization_liftedHuber_self
import Theorems.hex_51.hex_8c.Thm_FullFormalization_liftedHuber_zero
import Theorems.hex_0f.hex_53.Thm_FullFormalization_liftedHuber_zero_le_of_hasFirstSupport
import Theorems.hex_66.hex_69.Thm_FullFormalization_lt_gridDim
import Theorems.hex_18.hex_f3.Thm_FullFormalization_mom_eq
import Theorems.hex_d1.hex_c3.Thm_FullFormalization_mom_zero
import Theorems.hex_46.hex_44.Thm_FullFormalization_nagE_succ
import Theorems.hex_19.hex_9c.Thm_FullFormalization_nagE_zero
import Theorems.hex_68.hex_d3.Thm_FullFormalization_nagX_succ
import Theorems.hex_c8.hex_0b.Thm_FullFormalization_nagX_zero
import Theorems.hex_2e.hex_7f.Thm_FullFormalization_nagY_succ
import Theorems.hex_3e.hex_57.Thm_FullFormalization_nagY_zero
import Theorems.hex_ef.hex_8c.Thm_FullFormalization_nag_loss
import Theorems.hex_07.hex_f8.Thm_FullFormalization_nag_output
import Theorems.hex_bb.hex_12.Thm_FullFormalization_nag_trajectory
import Theorems.hex_5a.hex_3c.Thm_FullFormalization_nat_mul_c_le
import Theorems.hex_26.hex_18.Thm_FullFormalization_norm_normalizeVec
import Theorems.hex_15.hex_2a.Thm_FullFormalization_openBest_eq_zero
import Theorems.hex_26.hex_56.Thm_FullFormalization_openQueries_support
import Theorems.hex_44.hex_ad.Thm_FullFormalization_opening_le_half
import Theorems.hex_4d.hex_98.Thm_FullFormalization_oracleOf_gradient
import Theorems.hex_27.hex_3b.Thm_FullFormalization_orthProjL_apply
import Theorems.hex_1c.hex_89.Thm_FullFormalization_portfolioOutput_gd
import Theorems.hex_34.hex_da.Thm_FullFormalization_portfolioOutput_grid
import Theorems.hex_88.hex_e9.Thm_FullFormalization_portfolioOutput_halfGD
import Theorems.hex_39.hex_a2.Thm_FullFormalization_portfolioOutput_nag
import Theorems.hex_f9.hex_75.Thm_FullFormalization_portfolioOutput_rand
import Theorems.hex_94.hex_2e.Thm_FullFormalization_portfolio_extremizer_value
import Theorems.hex_bd.hex_a0.Thm_FullFormalization_probeAt_apply_eq_zero
import Theorems.hex_d8.hex_4e.Thm_FullFormalization_probeAt_apply_eq_zero_of_opening
import Theorems.hex_4d.hex_bf.Thm_FullFormalization_probeAt_of_ne_zero
import Theorems.hex_0d.hex_b0.Thm_FullFormalization_probeAt_zero
import Theorems.hex_2f.hex_ae.Thm_FullFormalization_probeAxis_lt_of_ne_zero_of_lt_opening
import Theorems.hex_4c.hex_0c.Thm_FullFormalization_qLoss_extremizer
import Theorems.hex_15.hex_3c.Thm_FullFormalization_rand_loss_ge
import Theorems.hex_0b.hex_92.Thm_FullFormalization_rand_out_value_ge
import Theorems.hex_3d.hex_63.Thm_FullFormalization_rand_query_ge
import Theorems.hex_8d.hex_bb.Thm_FullFormalization_refineAxis_eq_of_lt
import Theorems.hex_41.hex_ef.Thm_FullFormalization_refineCandidate_apply_of_ge
import Theorems.hex_9a.hex_91.Thm_FullFormalization_refineLoop_succ
import Theorems.hex_25.hex_16.Thm_FullFormalization_refineLoop_zero_incumbent
import Theorems.hex_f8.hex_79.Thm_FullFormalization_tau_eq_inv
import Theorems.hex_de.hex_0c.Thm_FullFormalization_two_d_add_one
import Theorems.hex_8e.hex_21.Thm_FullFormalization_two_d_add_one_pos
import Theorems.hex_0d.hex_5a.Thm_FullFormalization_u_apply_eq_zero_of_lt
import Theorems.hex_88.hex_ff.Thm_FullFormalization_value_zero_le

open scoped Gradient RealInnerProductSpace Topology
open Set

set_option linter.unusedSectionVars false

namespace FullFormalization

noncomputable section

/-! ### Scalars: the cutoff `c = 1/(2 d_N+1)` and the value `B_N` -/





















/-! ### The value of `f_N` on vectors orthogonal to `u`

`LiftedHuber.liftedHuber_eq` gives `f_N(z) = H_c(⟪u,z⟫-1) + ½‖z - ⟪u,z⟫u‖²`;
on `u^⊥` the first term is the constant `H_c(-1) = c - c²/2 = B_N` (26.5)-(26.6)
and the second is `½‖z‖²`. -/







/-! ### The hidden direction and the first-coordinate support

`HiddenDirection.exists_unit_hidden_direction` supplies `u` with `‖u‖ = 1`,
`u j = 0` for every coordinate `j` with `j < N`, and `⟪u, q i⟫ = 0` for every
predetermined query.  Vectors whose coordinates `≥ N` vanish are exactly the
vectors of the source's "first `N` coordinate directions", and they are all
orthogonal to `u`. -/















/-! ### Section 27: the NAG trajectory on the extremizer -/

















/-! ### Section 28: the two gradient-descent strategies -/

























/-! ### Section 29: fixed-seed random search -/











/-! ### Section 30: grid-then-refine -/



























/-! ### Section 31: the five algorithms combined -/























end

end FullFormalization

open FullFormalization

open scoped Gradient RealInnerProductSpace Topology
open Set
set_option linter.unusedSectionVars false

theorem FullFormalization.exists_extremizer (N : ℕ) (hN : 1 ≤ N) (q : Fin N → GridSpace N) :
    ∃ u : GridSpace N, ‖u‖ = 1 ∧
      SNOf 1 1 (liftedHuber u N) (liftedHuber u N u) (portfolioOutput N u q hN) = tau N := by sorry

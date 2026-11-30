-- Prove2me | Theorems.hex_15.hex_3c.Thm_FullFormalization_rand_loss_ge
-- name    : FullFormalization.rand_loss_ge
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-09T06:44:55.365006+00:00
-- url     : https://prove2.me/theorems/153cb905-2d28-4a14-9e13-dcd2054c2718
-- title:
--   Random search is no better than NAG
-- statement:
--   On the extremizer $f_N$ built from a unit hidden direction $u$ and an orthogonal query list $q$, the normalised loss of fixed-seed random search is at least the value $B_N$ of the extremizer at the origin:
--
--   $$
--   B_N = f_N(0) = c - \frac{c^2}{2} \le q_{\mathrm{rand},N}(f_N), \qquad c = \frac{1}{2 d_N + 1}.
--   $$
--
--   Every predetermined query lies in $u^\perp$, where $f_N$ equals $B_N + \tfrac12\|\cdot\|^2$, so each queried value dominates $B_N$; the search outputs one of its own queries. Since $B_N - \tau_N = d_N/(2d_N+1)^2 > 0$, random search is in fact strictly worse than NAG.
-- source:
--   《有理动量 Nesterov 紧界与半径归一化五算法共同最坏情形 — 可审计完整证明稿》 (manuscript, 2026-10-08), §29, eq. (29.1)-(29.3); Lean: FullFormalization.CommonExtremizer lines 530-538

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
import Theorems.hex_46.hex_96.Thm_FullFormalization_Hc_of_abs_le
import Theorems.hex_2a.hex_d9.Thm_FullFormalization_Hc_of_le_abs
import Theorems.hex_8c.hex_bd.Thm_FullFormalization_Hc_zero
import Theorems.hex_ab.hex_bb.Thm_FullFormalization_RandomSearch_ofFn_eq_nil_iff
import Theorems.hex_cf.hex_f2.Thm_FullFormalization_RandomSearch_out_eq_of_run
import Theorems.hex_fa.hex_4a.Thm_FullFormalization_RandomSearch_out_mem
import Theorems.hex_e3.hex_7e.Thm_FullFormalization_RandomSearch_run_eq_none_iff
import Theorems.hex_70.hex_2a.Thm_FullFormalization_RandomSearch_run_eq_some_of_pos
import Theorems.hex_2b.hex_9a.Thm_FullFormalization_bestOf_cons
import Theorems.hex_02.hex_a3.Thm_FullFormalization_bestOf_eq_none_iff
import Theorems.hex_7b.hex_db.Thm_FullFormalization_bestOf_mem
import Theorems.hex_8e.hex_08.Thm_FullFormalization_d_nonneg
import Theorems.hex_c8.hex_a3.Thm_FullFormalization_foldl_bestStep_mem
import Theorems.hex_10.hex_9c.Thm_FullFormalization_foldl_bestStep_some
import Theorems.hex_50.hex_08.Thm_FullFormalization_inner_u_self
import Theorems.hex_f6.hex_39.Thm_FullFormalization_liftedHuberWith_self
import Theorems.hex_e0.hex_b1.Thm_FullFormalization_liftedHuber_c_le_one
import Theorems.hex_48.hex_8d.Thm_FullFormalization_liftedHuber_c_pos
import Theorems.hex_1e.hex_06.Thm_FullFormalization_liftedHuber_eq
import Theorems.hex_50.hex_a4.Thm_FullFormalization_liftedHuber_eq_BN_of_inner_zero
import Theorems.hex_2a.hex_10.Thm_FullFormalization_liftedHuber_ge_BN_of_inner_zero
import Theorems.hex_8c.hex_95.Thm_FullFormalization_liftedHuber_self
import Theorems.hex_0b.hex_92.Thm_FullFormalization_rand_out_value_ge
import Theorems.hex_3d.hex_63.Thm_FullFormalization_rand_query_ge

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

theorem FullFormalization.rand_loss_ge (N : ℕ) (hN : 1 ≤ N) (u : GridSpace N) (hu : ‖u‖ = 1)
    (q : Fin N → GridSpace N) (hq : ∀ i, ⟪u, q i⟫ = 0) :
    BN N (1 / (2 * d N + 1))
      ≤ qLoss 1 1 (liftedHuber u N) (liftedHuber u N u)
        (RandomSearch.out (oracleOf (liftedHuber u N)) q hN) := by sorry

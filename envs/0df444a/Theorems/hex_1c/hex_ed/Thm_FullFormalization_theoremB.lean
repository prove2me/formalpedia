-- Prove2me | Theorems.hex_1c.hex_ed.Thm_FullFormalization_theoremB
-- name    : FullFormalization.theoremB
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-09T08:33:32.024428+00:00
-- url     : https://prove2.me/theorems/1ced9b2a-c077-4732-933b-5737d15dd9de
-- title:
--   Theorem B in conditional form
-- statement:
--   For every $N \ge 1$, every $L>0$, $R>0$, every initial point $x_{\text{init}}$ of the grid space and every predetermined query list $q$, the five-strategy portfolio value $S_N$ obeys the matching two-sided bound
--   $$\forall f, x^\star, \mathrm{out}:\ \mathrm{AdmissibleUnique}(L,R,f,x_{\text{init}},x^\star) \Rightarrow S_N(f) \le \tau_N, \qquad \exists u:\ \|u\| = 1 \ \text{and}\ S_N(f_u) = \tau_N,$$
--   $$f_u = \mathrm{scaled}(L,R,x_{\text{init}},\mathrm{liftedHuber}\,u\,N), \qquad \tau_N = \frac{2}{N^2+7N+4},$$
--   where $S_N$ is the minimum of the five normalised losses $q_{A,N}$ over the declared outputs of the five strategies of §21 and $\mathrm{AdmissibleUnique}$ carries $L$-smoothness, the radius condition and the unique minimiser $x^\star$. Hence $\sup_f S_N(f) = \tau_N$ for every $N \ge 1$.
--   The upper half is §22: the minimum over the five strategies is at most the rational-NAG loss, and that loss is bounded by $\tau_N$. The lower half is §§23-31 transported by the scaling (32.1) of §32: the scaled lifted-Huber extremiser built from a hidden direction is an admissible unique-minimiser instance whose portfolio value on the declared outputs is exactly $\tau_N$.
--   The three scope restrictions of §36 are visible in the statement — the extremiser lives in dimension $2N+1$, the list $q$ is fixed before the function, and the quantifiers range over the outputs of the five fixed strategies rather than over arbitrary algorithms. The result is conditional on the single named hypothesis `TheoremAUpper N (GridSpace N)`, i.e. on Theorem A's upper bound.
-- source:
--   《有理动量 Nesterov 紧界与半径归一化五算法共同最坏情形 — 可审计完整证明稿》 (manuscript, 2026-10-08), §21-§22 (portfolio definition and upper bound) and §31-§32, eq. (32.1); Lean: FullFormalization.TheoremB lines 394-428

-- Generated from F:/20261008/FullFormalization\FullFormalization\TheoremB.lean (Phase 3): skeleton subtraction, proof cut at
-- valStart (Stage 2), docstring stripped, declaration hoisted to top
-- level with its fully dotted name; body is `:= by sorry`.
/-
  FullFormalization.TheoremB

  Source: `auditable_full_proof_nag_and_five_algorithm_cn.md`, sections 21, 22,
  31, 32 and 36.  This file is the *assembly* of Theorem B,

      sup_f S_N(f) = tau_N = 2 / (N^2 + 7 N + 4),      N >= 1            (B)

  from pieces that are already verified elsewhere.  The portfolio value is
  `PortfolioDefinitions.SNOf`: the minimum of the five normalised losses
  `q_{A,N}(f) = (f(x_{out,A}) - f⋆) / (L R^2)` of the five constructors of
  `PortfolioDefinitions.Strategy` (source lines 2079-2096).

  The two halves of (B) come from two different files.

  * **Upper half, source §22 (lines 2107-2150).**  `S_N(f) ≤ q_{NAG,N}(f) ≤ tau_N`:
    the portfolio minimum is at most the rational-NAG loss because `SN` is a
    `min` over the five strategies (`SN_le` at `Strategy.nag`, wired through
    `SNOf_le`), and the rational-NAG loss is bounded by `tau_N` by **Theorem A**
    (source (A), sections 17-20).  Here: `portfolio_upper_bound` (general
    `L, R, x_init`), `portfolio_upper_bound_normalized` (the `L = R = 1`,
    `x_init = 0` form, quantified over every admissible `f`).

  * **Lower half, source §§23-31 (lines 2152-2690).**  `CommonExtremizer.lean`
    builds the lifted Huber extremiser on the hidden direction `u` of Lemma 24.1
    in dimension `D = 2N+1` (source (23.1)) and proves on it
    `q_NAG = tau_N`, `q_GD ≥ tau_N`, `q_halfGD ≥ tau_N`, `q_rand > tau_N`,
    `q_grid > tau_N`, hence `S_N(f_N) = tau_N`.  This file re-uses those results
    verbatim through `exists_extremizer` and `theoremB_lower_bound`:
    `exists_extremizer_normalized`, `theoremB_lower_bound_eps`,
    `theoremB_sup_normalized`, `theoremB_normalized`.

  * **General scales, source §32 (lines 2688-2751).**  The extremiser of
    §§23-31 is built for `L = R = 1`, `x_init = 0`.  The scaling (32.1)

        f(x) = L R^2 f_N((x - x_init)/R)

    transports it to arbitrary `L > 0`, `R > 0`, `x_init`, and — source line
    2749 — leaves every `q_{A,N}` unchanged.  Here: `portfolioOutputScaled`,
    `qLoss_scaled` (from `Scaling.normalizedLoss_scaled`), and
    `portfolio_extremizer_scaled`.  The assembled headline `theoremB` fixes
    neither `L = R = 1` nor `x_init = 0`.

  **The single external input.**  `TheoremA.lean` does not exist in this project
  yet: the all-`N` upper bound (17.1) is not assembled because the concrete
  interior/terminal certificate identities (10.1)/(11.1) are still in progress
  (`FORMALIZATION_STATUS.md`, "Remaining gaps" 1-3).  Theorem A therefore enters
  this file as the single *named hypothesis*

      TheoremAUpper N E : ∀ L R f x_init xstar, 0 < R → Admissible L R f x_init xstar →
                            qLoss L R f (f xstar) (nagX f L x_init N) ≤ tau N,

  i.e. exactly the source's `q_{NAG,N}(f) ≤ tau_N` of §22 in the general form of
  Theorem A's statement (A).  Every theorem below carries it explicitly; the
  dependency is recorded in the docstring of each theorem that uses it.  Nothing
  else is assumed, and the file contains no `sorry`, `admit`, `axiom` or `unsafe`.

  **A note on `CommonExtremizer.theoremB_sup_eq_tau`.**  That theorem takes the
  universal upper bound as the hypothesis
  `hUpper : ∀ (u : GridSpace N) (out : Strategy → GridSpace N), SNOf 1 1
  (liftedHuber u N) (liftedHuber u N u) out ≤ tau N`, i.e. for an *arbitrary*
  tuple `out` of outputs.  That hypothesis is not derivable from Theorem A and is
  in fact false: `S_N` is the minimum of the five losses, so for a unit vector `u`
  taking all five outputs equal to a far-away point `t • w` (`w ⊥ u`, `‖w‖ = 1`,
  `t → ∞`) gives, by `CommonExtremizer.liftedHuber_eq_BN_of_inner_zero` and
  `LiftedHuber.liftedHuber_self`,

      SNOf 1 1 (liftedHuber u N) (liftedHuber u N u) (fun _ => t • w)
        = liftedHuber u N (t • w) - 0 = B_N + t^2/2 > tau_N      (`BN_sub_tau_pos`).
  The faithful reading of §22 is the one used below: the bound is stated for the
  *declared* portfolio outputs (the five concrete strategy runs, source §21), of
  which only the rational-NAG entry is read off.  `portfolio_upper_bound` is
  correspondingly stated for every output tuple whose NAG component is the
  genuine rational-NAG output — a strengthening of the needed statement, and one
  that the declared tuple satisfies by definition.

  **Scope (source §36, lines 2898-2912).**  The three scope conditions of the
  source are visible in the statements below.

  * (36.2) the common extremiser's dimension may depend on `N`; the sufficient
    construction is `D = 2N+1`.  This is the type `GridSpace N =
    EuclideanSpace ℝ (Fin (gridDim N))` with `GridRefine.gridDim N = 2*N+1`;
    `finrank_gridSpace` records that its dimension is `2*N+1`.
  * (36.3) random search runs on a **fixed predetermined query list**
    `q : Fin N → GridSpace N` — the source's fixed public seed
    (`RandomSearch.sampleSeed`); `q` is a parameter given *before* the function,
    and nothing below uses any property of the concrete PRNG stream.
  * (36.4) the result concerns exactly the five constructors of
    `PortfolioDefinitions.Strategy`; `SN` is the `min` over those five, and no
    quantifier over arbitrary algorithms appears anywhere.  The quantifiers over
    `out : Strategy → E` below range over *outputs* of those five fixed
    strategies (each `out A` is determined by the run of strategy `A` on the
    function), not over algorithms.

  **Scalar-multiplication note.**  As everywhere in this project, every scalar
  multiple of a vector is written with an explicitly typed scalar
  (`((1 : ℝ) / 2) • v`, not `(1 / 2) • v`), because a bare numeral after `•` is
  elaborated at `ℕ`.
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
import Definitions.hex_27.hex_ab.Def_Scaling
import Definitions.hex_89.hex_37.Def_TheoremB
import Theorems.hex_e5.hex_55.Thm_FullFormalization_portfolio_extremizer_scaled
import Theorems.hex_a3.hex_35.Thm_FullFormalization_portfolio_upper_bound

open scoped Gradient RealInnerProductSpace
open Set

set_option linter.unusedSectionVars false

namespace FullFormalization

noncomputable section

/-! ## 0.  The single external input: Theorem A's upper bound

`TheoremA.lean` is not present in this project (see the module docstring), so the
one thing this file cannot prove is isolated as a named proposition.  It is
exactly the source's `q_{NAG,N}(f) ≤ tau_N` (the first display of §22) in the
general form in which Theorem A (source (A), §17-§20) states its bound. -/



variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]



/-! ## 1.  Section 22: the portfolio upper bound -/





/-! ### The declared five-strategy output map of §21

`CommonExtremizer.portfolioOutput` is the declared output tuple `A ↦ x_{out,A}` for
the extremiser family: `GD.out` with step `1`, `halfGD.out` with step `1`,
`nagX · 1 0 N`, the fixed-seed random search on the predetermined list `q`, and
grid-then-refine.  The map below is the same tuple for an *arbitrary* function of
`GridSpace N`; it agrees with `portfolioOutput` on the extremisers
(`portfolioOutputOf_liftedHuber`). -/







/-! ## 2.  Section 31: the lower bound, in this file's output convention -/











/-! ## 3.  Section 32: general `L, R, x_init` -/









/-! ## 4.  Sections 31 and 32 combined: Theorem B -/





end

end FullFormalization

open FullFormalization

open scoped Gradient RealInnerProductSpace
open Set
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

theorem FullFormalization.theoremB (N : ℕ) (hN : 1 ≤ N) (q : Fin N → GridSpace N)
    (hNAG : TheoremAUpper N (GridSpace N)) (L R : ℝ) (hL : 0 < L) (hR : 0 < R)
    (x_init : GridSpace N) :
    (∀ (f : GridSpace N → ℝ) (xstar : GridSpace N) (out : Strategy → GridSpace N),
        AdmissibleUnique L R f x_init xstar → out Strategy.nag = nagX f L x_init N →
        SNOf L R f (f xstar) out ≤ tau N) ∧
      (∃ u : GridSpace N, ‖u‖ = 1 ∧
        AdmissibleUnique L R (scaled L R x_init (liftedHuber u N)) x_init (x_init + R • u) ∧
        SNOf L R (scaled L R x_init (liftedHuber u N))
          ((scaled L R x_init (liftedHuber u N)) (x_init + R • u))
          (portfolioOutputScaled R x_init u q hN) = tau N) ∧
      tau N = 2 / ((N : ℝ) ^ 2 + 7 * (N : ℝ) + 4) := by sorry

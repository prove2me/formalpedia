-- Prove2me | Theorems.hex_28.hex_98.Thm_CorrelatedAuctionComplexity_Main_grid_fixpoint_eol
-- name    : CorrelatedAuctionComplexity.Main.grid_fixpoint_eol
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:15:34.030039+00:00
-- url     : https://prove2.me/theorems/2898ca2b-93ee-5042-87f7-101808c91c7b
-- title:
--   Approximate fixed points of polynomial-time Lipschitz cube maps on a grid are in PPAD
-- statement:
--   Let $P$ be a search problem on bit strings. Suppose that to every instance $s$ we attach, by polynomial-time computable functions, a dimension $d=d(s)$ (computed in unary), a grid size $M=M(s)\ge 1$ (in binary), a rational number $L=L(s)\ge 0$, a map $T_s:\mathbb Q^{d}\to\mathbb Q^{d}$ (computable in polynomial time from $s$ and the point) and an answer map $z\mapsto \mathrm{ans}(s,z)$ (also polynomial-time). Assume that for every valid instance $s$:
--
--   1. $T_s$ maps the cube $[0,1]^d$ into itself;
--   2. $T_s$ is $L$-Lipschitz on $[0,1]^d$ in the sup-norm: $\|z-z'\|_\infty\le\delta$ implies $\|T_s z-T_s z'\|_\infty\le L\delta$;
--   3. every grid point $z\in[0,1]^d$, i.e. every point whose coordinates have the form $z_i=\min\{1,(d+1)\lambda_i/M\}$ with integers $0\le\lambda_i\le M$, with
--   $$\|T_s z - z\|_\infty\;\le\;\frac{(d+1)\,d\,\bigl(2(d+1)(1+L)+2\bigr)}{M}$$
--   yields a correct answer $\mathrm{ans}(s,z)$ of $P$ on $s$.
--
--   Then $P$ polynomial-time reduces to End-of-Line, i.e. $P$ lies in PPAD (as far as the reduction is concerned).
--
--   This is the standard fact that approximate Brouwer fixed points of explicit Lipschitz maps can be found by Sperner path following: a Kuhn triangulation of the order simplex with $M$ grid steps, a labelling that compares $T_s$ with the identity, and the doors-and-rooms graph form an End-of-Line instance whose solutions are complete rooms, which are approximate fixed points. It is the membership engine for approximate equilibria of the auctions in this mission.
--
--   **Formalization Note** Points are lists of rationals; the instance string is in `List Bool`, poly-time is Complexitylib's `ComputableInPolyTime` with encodings `encBits`, `encUnary`, `encNat`, `encList Encoding.encRat`, and the reduction is `CardinalMatching.SearchReduces P QuasiStrictNE.EndOfLine`.
-- source:
--   Chen, Chen, Cui, Pires, Stockwell, On the Complexity of Mixed Equilibria in First-Price Auctions with Correlated Priors, arXiv:2610.07858v1, Section 4.7 (proof of Lemma 16, which invokes Etessami–Yannakakis 2010, Proposition 2.2: weak approximate fixed points of polynomially computable, polynomially continuous maps are in PPAD)

import Definitions.hex_f6.hex_56.Def_LinearChoresCLS_LinearNashCodec
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_7b.hex_8d.Def_QuasiStrictNE_EndOfLine

set_option autoImplicit false

open Turing.MultiTapeTM in
theorem CorrelatedAuctionComplexity.Main.grid_fixpoint_eol (P : TetrisHard.Rows.SearchProblem)
    (dF MF : List Bool → ℕ) (Lf : List Bool → ℚ)
    (Tm : List Bool → List ℚ → List ℚ) (ans : List Bool → List ℚ → List Bool)
    (hd : ComputableInPolyTime dF encBits encUnary)
    (hM : ComputableInPolyTime MF encBits encNat)
    (hT : ComputableInPolyTime (fun p : List Bool × List ℚ => Tm p.1 p.2)
      (encPair encBits (encList Encoding.encRat)) (encList Encoding.encRat))
    (hA : ComputableInPolyTime (fun p : List Bool × List ℚ => ans p.1 p.2)
      (encPair encBits (encList Encoding.encRat)) encBits)
    (hspec : ∀ s, P.valid s →
      1 ≤ MF s ∧ 0 ≤ Lf s ∧
      (∀ z : List ℚ, z.length = dF s → (∀ i < dF s, 0 ≤ z.getD i 0 ∧ z.getD i 0 ≤ 1) →
        ∀ i < dF s, 0 ≤ (Tm s z).getD i 0 ∧ (Tm s z).getD i 0 ≤ 1) ∧
      (∀ z z' : List ℚ, z.length = dF s → z'.length = dF s →
        (∀ i < dF s, 0 ≤ z.getD i 0 ∧ z.getD i 0 ≤ 1) →
        (∀ i < dF s, 0 ≤ z'.getD i 0 ∧ z'.getD i 0 ≤ 1) →
        ∀ δ : ℚ, 0 ≤ δ → (∀ i < dF s, |z.getD i 0 - z'.getD i 0| ≤ δ) →
          ∀ i < dF s, |(Tm s z).getD i 0 - (Tm s z').getD i 0| ≤ Lf s * δ) ∧
      (∀ z : List ℚ, z.length = dF s →
        (∀ i < dF s, ∃ l : ℕ, l ≤ MF s ∧ z.getD i 0 = min 1 (((dF s : ℚ) + 1) * (l : ℚ) / (MF s : ℚ))) →
        (∀ i < dF s, |(Tm s z).getD i 0 - z.getD i 0| ≤
          ((dF s : ℚ) + 1) * ((dF s : ℚ) * (2 * ((dF s : ℚ) + 1) * (1 + Lf s) + 2)) / (MF s : ℚ)) →
        P.answer s (ans s z))) :
    CardinalMatching.SearchReduces P QuasiStrictNE.EndOfLine := by sorry

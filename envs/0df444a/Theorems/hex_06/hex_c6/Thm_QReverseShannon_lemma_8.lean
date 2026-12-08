-- Prove2me | Theorems.hex_06.hex_c6.Thm_QReverseShannon_lemma_8
-- name    : QReverseShannon.lemma_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:40:10.410481+00:00
-- url     : https://prove2.me/theorems/06c6dcbe-b97e-5734-9e71-e20d23a80bdd
-- title:
--   Lemma 8 — two-stage covering lemma
-- statement:
--   Let $E_{XY}$, $E_{XW}$, $E_{WY}$ be regular bipartite graphs with edges, whose unweighted channels satisfy $\mathcal N=\mathcal N_2\circ\mathcal N_1$. Let $\gamma$ be real and $r,m$ positive integers with $m=\gamma|X||W|/|E_{XW}|$, $r=|E_{XY}||W|/(|E_{WY}||X|)$ and $rm\le|W|$, and let $\varepsilon>0$. Choose disjoint sets $W_1,\dots,W_r\subseteq W$ of size $m$ at random. The protocol is: shared $i$ uniform; Alice sends the index of a uniformly random $w_{i,j}\in\Gamma_{XW}(x)\cap W_i$; Bob outputs $y$ with probability $\mathcal N_2(y|w_{i,j})$. Then, with probability at least $1-2|E_{XY}|e^{-\gamma\varepsilon^2/32}$, $\|\mathcal N(\cdot|x)-\tilde{\mathcal N}(\cdot|x)\|_1\le\varepsilon$ for all $x$.
--
--   Differences from the source:
--   - encoding: choose disjoint sets W_1..W_r ⊂ W at random, each of size m, W_i = {w_{i,1},...,w_{i,m}} → a uniformly random injection f : [r]×[m] ↪ W, w_{i,j} = f(i,j); reason: the induced law of the ordered sets is the uniform one
--   - encoding: the random choice of r disjoint m-subsets → hypothesis r m ≤ |W|; reason: the choice exists only then; excludes only the case where the lemma's random object is undefined
--   - encoding: regular graphs defining channels → 0 < |E_XY|, 0 < |E_XW|, 0 < |E_WY|; reason: excludes only empty graphs, whose unweighted maps are not channels
--   - reading: Γ(x) ∩ W_i in step 2 → Γ_XW(x) ∩ W_i; reason: the paper's own formula for Ñ on p. 16 uses Γ_XW
--   - encoding: ε (an error tolerance) → 0 < ε; reason: nondegeneracy only
-- source:
--   Bennett, Devetak, Harrow, Shor, Winter, The quantum reverse Shannon theorem and resource tradeoffs for simulating quantum channels, arXiv:0912.5537v5, Lemma 8, p. 16

import Definitions.hex_0f.hex_35.Def_QReverseShannon_Covering

/-!
Bennett, Devetak, Harrow, Shor, Winter, arXiv:0912.5537v5, Lemma 8, p. 16 (setting of Sec. III-A,
p. 16: unweighted channels `N`, `N_1`, `N_2` of regular graphs `E_XY`, `E_XW`, `E_WY` with
`N = N_2 ∘ N_1`): "Choose positive integers r, m such that `m = γ|X||W|/|E_XW|` and
`r = |E_XY||W|/|E_WY||X|`. Choose disjoint sets `W_1, …, W_r ⊂ W` at random, each of size m. …
Then it holds with probability `≥ 1 − 2|E_XY|e^{−γε²/32}` that `‖N(·|x) − Ñ(·|x)‖₁ ≤ ε` for all x."
-/

namespace QReverseShannon

/-- **Lemma 8 (two-stage covering lemma).** For regular graphs `E_XY`, `E_XW`, `E_WY` (all with
edges) whose unweighted channels satisfy `N = N₂ ∘ N₁`, a real `γ` and positive integers `r, m`
with `m = γ|X||W|/|E_XW|`, `r = |E_XY||W|/(|E_WY||X|)` and `rm ≤ |W|`, and `ε > 0`: a uniformly random
choice of disjoint ordered `m`-subsets `W_1, …, W_r ⊆ W` (an injection `[r] × [m] ↪ W`) gives
`‖N(·|x) − Ñ(·|x)‖₁ ≤ ε` for all `x` with probability at least `1 − 2|E_XY| e^{−γε²/32}`. -/
theorem lemma_8 {X W Y : Type} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] [Fintype Y]
    [DecidableEq Y] (Exy : Finset (X × Y)) (Exw : Finset (X × W)) (Ewy : Finset (W × Y))
    (hxy : IsBiregular Exy) (hxw : IsBiregular Exw) (hwy : IsBiregular Ewy)
    (hxy0 : 0 < Exy.card) (hxw0 : 0 < Exw.card) (hwy0 : 0 < Ewy.card)
    (hcomp : ∀ x y, unw Exy x y = ∑ w, unw Exw x w * unw Ewy w y)
    (γ : ℝ) (r m : ℕ) (hr : 0 < r) (hm : 0 < m)
    (hmγ : (m : ℝ) = γ * Fintype.card X * Fintype.card W / Exw.card)
    (hrdef : (r : ℝ) = Exy.card * Fintype.card W / (Ewy.card * Fintype.card X))
    (hrmW : r * m ≤ Fintype.card W) (ε : ℝ) (hε : 0 < ε) :
    1 - 2 * (Exy.card : ℝ) * Real.exp (-(γ * ε ^ 2) / 32) ≤
      ((Finset.univ.filter (fun f : Fin r × Fin m ↪ W =>
          ∀ x, ∑ y, |unw Exy x y - cov2Tilde Exw (unw Ewy) f x y| ≤ ε)).card : ℝ) /
        (Fintype.card (Fin r × Fin m ↪ W) : ℝ) := by sorry

end QReverseShannon

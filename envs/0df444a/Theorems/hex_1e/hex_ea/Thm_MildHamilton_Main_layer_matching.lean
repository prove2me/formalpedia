-- Prove2me | Theorems.hex_1e.hex_ea.Thm_MildHamilton_Main_layer_matching
-- name    : MildHamilton.Main.layer_matching
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:07:40.833522+00:00
-- url     : https://prove2.me/theorems/1eeaba2c-2a76-5f8f-8051-78e6c91b2f8a
-- title:
--   Lemma 5.1 between consecutive layers: a perfect matching $L_0\cup X\to R_0\cup Y$
-- statement:
--   Let $0<\delta\le\frac12$, $D>0$, and let $(L_0,R_0)$ be a good pair of a graph $G$ with parameters $D,\delta$ (in particular $G[L_0,R_0]$ is $\frac{\delta D}{5|L_0|}$-cut-dense and all degrees into $L_0$ and $R_0$ are $(1\pm\frac\delta{100})D$), with $|L_0|\ge1$. Let $X,Y$ be disjoint sets of equal size, disjoint from $L_0\cup R_0$, such that
--   1. every $x\in X$ has at least $D/2$ neighbours in $R_0$ and every $y\in Y$ has at least $D/2$ neighbours in $L_0$;
--   2. every $v\in R_0$ has at most $\delta D/100$ neighbours in $X$ and every $v\in L_0$ has at most $\delta D/100$ neighbours in $Y$.
--
--   Then there is a bijection $f:L_0\cup X\to R_0\cup Y$ with $v f(v)\in E(G)$ for every $v$, i.e. a perfect matching of $G$ between $L_0\cup X$ and $R_0\cup Y$.
--
--   This is Lemma 5.1 with $\alpha=\delta/5$ and $\eta=\delta/100$, in the form in which it is applied between consecutive layers $L_i=C_i\cup X_i$ in the proof of Theorem 1.3 (p. 13).
-- source:
--   Muyesser, Hamiltonicity of mildly pseudorandom regular graphs, STOC 2027 submission #233, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/233.pdf, Lemma 5.1, p. 11, as applied on p. 13

import Mathlib
import Definitions.hex_69.hex_7e.Def_MildHamilton_Main_Spectral
import Definitions.hex_8b.hex_99.Def_MildHamilton_Main_Assembly
import Definitions.hex_03.hex_19.Def_ExplicitExpanders_Attach_IsNDLambda

namespace MildHamilton.Main

/-- Lemma 5.1 in the form used between consecutive layers: a good pair `(L0, R0)` perturbed by small sets
`X`, `Y` of equal size (each vertex of `X`, `Y` sees at least `D/2` of the opposite layer, each layer
vertex sees at most `δ D/100` of the added set) has a perfect matching `L0 ∪ X → R0 ∪ Y` along edges of `G`. -/
theorem layer_matching {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L0 R0 X Y : Finset V) (D δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hD : 0 < D) (hL : 1 ≤ L0.card)
    (hgood : GoodPair G L0 R0 D δ)
    (hLX : Disjoint L0 X) (hLY : Disjoint L0 Y) (hRX : Disjoint R0 X) (hRY : Disjoint R0 Y)
    (hXY : Disjoint X Y) (hXYc : X.card = Y.card)
    (hX : ∀ x ∈ X, D / 2 ≤ (nbrCount G x R0 : ℝ)) (hY : ∀ y ∈ Y, D / 2 ≤ (nbrCount G y L0 : ℝ))
    (hR0X : ∀ v ∈ R0, (nbrCount G v X : ℝ) ≤ δ * D / 100)
    (hL0Y : ∀ v ∈ L0, (nbrCount G v Y : ℝ) ≤ δ * D / 100) :
    ∃ f : ↥(L0 ∪ X) → ↥(R0 ∪ Y), Function.Bijective f ∧ ∀ x : ↥(L0 ∪ X), G.Adj (x : V) (f x : V) := by sorry

end MildHamilton.Main

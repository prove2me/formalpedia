-- Prove2me | Theorems.hex_0c.hex_98.Thm_TransvCZAlmostGood_proposition_5_4
-- name    : TransvCZAlmostGood.proposition_5_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:10.179964+00:00
-- url     : https://prove2.me/theorems/0c98fd3d-aad7-5219-a255-389b13fc691b
-- title:
--   Proposition 5.4 — pullback along a covering commutes with the cup product
-- statement:
--   Let $P:\tilde X\to X$ be a covering map of a finite regular cell complex, $\mathcal F,\mathcal G$ sheaves on $X$ over $\mathbb F_q$ ($q$ a power of $2$), and let the cup products on $X$ and on $\tilde X$ (with the pullback sheaves) be defined with compatible approximate inverses (5.16). For $\alpha\in C^p(X,\mathcal F)$, $\beta\in C^q(X,\mathcal G)$,
--   $$P^\#(\alpha\smile\beta)=(P^\#\alpha)\smile(P^\#\beta).\tag{5.39}$$
--
--   Differences from the source:
--   - reading: covering map (Definition 5.1, topological) → IsCovering: the poset characterisation (5.3)–(5.4) with the cell structure induced through P (dimension preserved); reason: the paper states the equivalence for finite cell posets with the Alexandrov topology (p. 32–33)
--   - reading: cup/cap products on X and X̃ (each with some approximate inverse) → the approximate inverses on sd X and sd X̃ are compatible in the sense of (5.16); reason: the products depend on the choice of approximate inverse (p. 16) and the proof uses the compatibility of Proposition 5.3 (diagrams p. 36–37); without it the identity fails for unrelated choices
--   - generalization: finite regular cell complex (Definition 2.1) → regular cell poset `IsRegularCellPoset`: graded, even diamonds, two vertices per edge, closed cells F2-acyclic; reason: these are the properties of a regular CW face poset the paper uses (pp. 4, 12–14); every face poset of a finite regular cell complex satisfies them, so the Lean statement specializes to the source
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Proposition 5.4, eq. (5.39), p. 36

import Mathlib
import Definitions.hex_ac.hex_c7.Def_TransvCZAlmostGood_Covering

namespace TransvCZAlmostGood

/-- Proposition 5.4: the cochain pullback along a covering map commutes with the cup product,
`P^#(α ⌣ β) = (P^#α) ⌣ (P^#β)` (eq. (5.39)), for cup products defined with compatible approximate
inverses on `X` and `X̃` (eq. (5.16)). -/
theorem proposition_5_4 {Xt X : Type} [PartialOrder Xt] [Fintype Xt] [CellPoset Xt]
    [PartialOrder X] [Fintype X] [CellPoset X] (hX : IsRegularCellPoset X)
    {K : Type} [Field K] [Fintype K] [CharP K 2] (P : Xt → X) (hP : IsCovering P)
    (A : (SD X → K) →ₗ[K] (X → K)) (hA : IsApproxInverse A)
    (At : (SD Xt → K) →ₗ[K] (Xt → K)) (hAt : IsApproxInverse At)
    (hcomp : CompatibleApprox P hP.mono A At) (F G : PSheaf K X) (p q : ℕ)
    (α : Cochain F) (β : Cochain G) (hα : IsDeg p α) (hβ : IsDeg q β) :
    pullCochain P hP.mono (F.tensor G) (cellCup A p q F G α β) =
      cellCup At p q (F.pullback P hP.mono) (G.pullback P hP.mono)
        (pullCochain P hP.mono F α) (pullCochain P hP.mono G β) := by sorry

end TransvCZAlmostGood

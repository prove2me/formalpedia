-- Prove2me | Theorems.hex_22.hex_8c.Thm_ForgetAlt_lemma_3_9_math
-- name    : ForgetAlt.lemma_3_9_math
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:04:21.907458+00:00
-- url     : https://prove2.me/theorems/228c224b-9ae1-5027-83b7-6158aa5df422
-- title:
--   Lemma 3.9 (localized reconstruction) without the running time
-- statement:
--   Let $(G,M)$ be a matching system with an augmenting path, shortest augmenting paths having length $2\ell+1$. Let $T$ be any alternating base tree with arbitrarily fixed minimum incoming edges, and let $e=\{y,z\}$ be a critical edge of volume
--
--   $$\mathrm{vlevel}(e)=2\ell+5$$
--
--   such that $y\in V(T(u))$ and $z\in V(T(t))$ for two distinct free vertices $u\neq t$. Then $\mathrm{PathConstruction}(T,u,t,\mathrm{odd},e)$ returns a shortest augmenting path $X=X[u,y]\circ e\circ X[z,t]$ from $u$ to $t$, where $X[u,y]$ lies in $T(u)$, $X[z,t]$ lies in $T(t)$, and every non-tree edge of $X$ other than $e$ has volume less than $2\ell+5$.
--
--   This is the mathematical content of the milestone Lemma 3.9 without the word-RAM time bound. It converts each double path into a shortest augmenting path.
--
--   **Formalization Note** The vertex list of $X$ splits as $X_1 \mathbin{+\!\!+} X_2$ with $X_1$ ending at $y$ and $X_2$ starting at $z$.
-- source:
--   Izumi–Kitamura–Yamaguchi, Forgetting Alternation and Blossoms, STOC 2027 submission #1676, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1676.pdf, Lemma 3.9, printed pp.22–23 (PDF pp.23–24)

import Mathlib
import Definitions.hex_18.hex_98.Def_ForgetAlt_PathConstruction

namespace ForgetAlt

open BergeMatching.Core

theorem lemma_3_9_math {V : Type} [Finite V] (G : SimpleGraph V) (M : G.Subgraph)
    (hM : M.IsMatching) (hA : HasAugPath M) (par : ExtV V → ExtV V) (hT : IsABT G M par)
    (mie : ExtV V → Sym2 (ExtV V)) (hmie : MIEChoice G M par mie) (y z u t : V)
    (hcrit : IsCritical G M s(.orig y, .orig z))
    (hvol : vlevelE G M s(.orig y, .orig z) = ((2 * ell M + 5 : ℕ) : ℕ∞))
    (hu : IsNeutral M u) (ht : IsNeutral M t) (hut : u ≠ t)
    (hyu : InSubtree G M par (.orig u) (.orig y)) (hzt : InSubtree G M par (.orig t) (.orig z)) :
    ∃ (X : G.Walk u t) (X₁ X₂ : List V),
      PCReturns G M par mie (.orig u) (.orig t) .odd s(.orig y, .orig z) (X.support.map .orig) ∧
      IsShortestAugPath M X ∧ X.support = X₁ ++ X₂ ∧ X₁.getLast? = some y ∧
      X₂.head? = some z ∧ (∀ w ∈ X₁, InSubtree G M par (.orig u) (.orig w)) ∧
      (∀ w ∈ X₂, InSubtree G M par (.orig t) (.orig w)) ∧
      (∀ e ∈ X.edges, e ≠ s(y, z) → ¬ IsTreeEdge G M par (e.map .orig) →
        vlevelE G M (e.map .orig) < ((2 * ell M + 5 : ℕ) : ℕ∞)) := by sorry

end ForgetAlt

-- Prove2me | Theorems.hex_08.hex_5a.Thm_BlackBoxContracts_lemma_5_3
-- name    : BlackBoxContracts.lemma_5_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:36:38.494483+00:00
-- url     : https://prove2.me/theorems/085a59d6-708f-5503-b800-e24b714d5dd0
-- title:
--   Lemma 5.3 (corrected: supermodular with j ∉ S') — if the others play supersets of T_{−i}, agent i has a best response containing T_i
-- statement:
--   Let $f\ge0$ be normalized, monotone and supermodular, $c_j\ge0$, $\alpha$ a contract, $D$ a correlated equilibrium of $\alpha$ and $T=\bigcup_{S\in\mathrm{supp}(D)}S$. For every agent $i$ and every choice $S$ of the other agents with $T_j\subseteq S_j$ for all $j\ne i$, some $X\subseteq A_i$ with $T_i\subseteq X$ maximizes $\alpha_i f(X\cup S_{-i})-c(X)$ over $X\subseteq A_i$.
--
--   Differences from the source:
--   - correction: supermodular: f(j | S) ≤ f(j | S') for S ⊆ S' and any j ∈ A (p. 12) → the same inequality for every j ∉ S' (IsSupermodular); reason: with j ∈ S' ∖ S the printed version forces f(j | S) ≤ 0, so a monotone f would be constant; Table 5 (p. 23), which the paper calls supermodular, violates it (f(2 | ∅) = 1 > f(2 | {1,2}) = 0); j ∉ S' is the standard definition the proofs use (p. 21: f(i | S ∖ {i}) ≤ f(i | S' ∖ {i}))
--   - encoding: the setting of the proof of Theorem 5.2 (α, D a CE, T) → hypotheses of the lemma; the other agents' sets are given by a set S of actions (only S_{−i} enters); reason: the lemma is stated inside that proof
-- source:
--   arXiv:2511.19358v1, Lemma 5.3, p. 22

import Mathlib
import Definitions.hex_8f.hex_de.Def_BlackBoxContracts_Model
import Definitions.hex_49.hex_f8.Def_BlackBoxContracts_RewardClasses

set_option autoImplicit false

namespace BlackBoxContracts

/-- **Lemma 5.3** (proof of Theorem 5.2, arXiv:2511.19358v1, p. 22). Setting of the proof of
Theorem 5.2: a supermodular reward, a contract `α` and a correlated equilibrium `D` of `α`, and
`T = ⋃_{S ∈ supp(D)} S`. For every agent `i`, assuming that every agent `j ≠ i` selects a set of
actions `S_j` with `T_j ⊆ S_j` (`S_{-i} = ⋃_{j≠i} S_j`), there is a set `S_i` with `T_i ⊆ S_i` that is
agent `i`'s best response, i.e. `S_i ∈ argmax_{X_i ⊆ A_i} α_i f(X_i ∪ S_{-i}) − c(X_i)`.

The other agents' choices are given by a set `S` of actions with `T_j ⊆ S` for every `j ≠ i`; only
`S_{-i}` enters. Standing assumptions: `f ≥ 0`, `f(∅) = 0`, `f` monotone, supermodular (`j ∉ S'`),
costs `c_j ≥ 0`. -/
theorem lemma_5_3 {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]
    (owner : T → ι) (f : Finset T → ℝ) (c : T → ℝ) (α : ι → ℝ) (D : PMF (Finset T))
    (hf0 : IsNonneg f) (hfn : IsNormalized f) (hmono : IsMonotone f) (hsup : IsSupermodular f)
    (hc : ∀ j, 0 ≤ c j) (hα : IsContract α) (hD : (Model.additive owner f c).IsCE α D)
    (i : ι) (S : Finset T)
    (hS : ∀ j, j ≠ i →
      (Model.additive owner f c).own ((Finset.univ.filter fun X : Finset T => D X ≠ 0).sup id) j ⊆ S) :
    ∃ X ⊆ (Model.additive owner f c).actions i,
      (Model.additive owner f c).own ((Finset.univ.filter fun X : Finset T => D X ≠ 0).sup id) i ⊆ X ∧
      ∀ X' ⊆ (Model.additive owner f c).actions i,
        α i * f (X' ∪ (Model.additive owner f c).others S i) - (Model.additive owner f c).cost i X' ≤
          α i * f (X ∪ (Model.additive owner f c).others S i) - (Model.additive owner f c).cost i X := by sorry

end BlackBoxContracts

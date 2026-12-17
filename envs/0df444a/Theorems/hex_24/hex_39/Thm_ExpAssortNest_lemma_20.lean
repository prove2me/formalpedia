-- Prove2me | Theorems.hex_24.hex_39.Thm_ExpAssortNest_lemma_20
-- name    : ExpAssortNest.lemma_20
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T22:03:46.837274+00:00
-- url     : https://prove2.me/theorems/24394b2b-0128-532e-a47b-39eab46286c2
-- title:
--   Lemma 20 — nest–item case: two independent equations identify λ_{N(i)} and log w_j
-- statement:
--   Let $N(i)$ be an item-level nest (item children only) and $j$ an item, siblings in the tree, and take the Section 3 design. For a scale $c>0$, $w_k=v_k/c$ ($k\in N(i)$) and $\log w_j=\log v_j-\lambda_{N(i)}\log c$: (1) for every $S\subseteq[n]$ meeting $N(i)$ and containing $j$,
--   $$\log\frac{P(N(i)\mid S)}{\phi(j,S)}=\lambda_{N(i)}\log\sum_{k\in S\cap N(i)}w_k-\log w_j;$$
--   (2) if moreover $|N(i)|\ge2$, there are $S_1,S_2\in S\cup\{[n]\}$, each meeting $N(i)$ and containing $j$, whose two equations are linearly independent (nonzero $2\times2$ determinant) for every scale, so $(\lambda_{N(i)},\log w_j)$ is the unique solution.
--
--   Differences from the source:
--   - generalization: 'under Assumptions 12 and 15' (the existence part) → part (2) assumes |N(i)| ≥ 2; Assumptions 12 and 15 not assumed; part (1), the identity, is unconditional as printed; reason: the printed Assumption 15 implies |N(i)| ≥ 2: a singleton nest {i} lies inside the proper design assortment S_{ℓ,−σ_ℓ(j)} (σ_ℓ(i) ≠ σ_ℓ(j)) while its parent is offered only partially, and the two Assumption 15 quantities then coincide for every parameter value; the proof (p. 47) uses only the design and two distinct items of N(i). So every instance of the printed lemma is covered; without the size condition the conclusion fails (for a singleton nest the 2×2 system is singular)
--   - reading: w_j, the weight v_j normalized to the scale of N(i), with c_{N(i)} = 1 → arbitrary scale c > 0, log w_j = log v_j − λ_{N(i)} log c; reason: with c = 1 this is the printed log v_j (p. 47)
--   - reading: 'any offered assortment S', 'at least two assortments … linearly independent', 'identifiable' → any S ⊆ [n] meeting N(i) with j ∈ S; two assortments of S ∪ {[n]} of that kind with nonzero determinant; uniqueness of the solution; reason: the proof uses [n] and one design assortment
--   - reading: N(i) an item-level nest and item j siblings → IsItemLevel (parItem i) and parNode (parItem i) = some (parItem j); reason: the augmented tree treats j as a terminal child of the common parent
--   - generalization: a rooted tree of depth d (every leaf at depth d) → any finite rooted tree with the items as leaves (DLevelNL n m); reason: the depth-d trees are instances; the proof does not use the depth
--   - encoding: items [n] = {1,…,n}, outside option 0, digit positions ℓ = 1..L, digits 0..b−1, adjacency entries in {0, 1, null} → Fin n, none : Option (Fin n), Fin L, Fin b, Option Bool (none = null); reason: Lean convention; same instances
-- source:
--   Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest Identification, arXiv:2602.16137v2, Lemma 20, pp. 46–47

import Mathlib
import Definitions.hex_64.hex_b3.Def_ExpAssortNest_Design
import Definitions.hex_07.hex_fc.Def_ExpAssortNest_DLevelModel

namespace ExpAssortNest

/-- **Lemma 20** (Nest–item case; Yu, Ma and Zhao, Experimental Assortments for Choice Estimation
and Nest Identification, arXiv:2602.16137v2, Lemma 20, pp. 46–47). Let `N(i)` be an
item-level nest and `j` an item, siblings in the tree. For any offered assortment `S`,
`log[P(N(i) | S) / φ(j, S)]` is a linear expression in the unknowns `λ_{N(i)}` and `log w_j`,
with known coefficients `log ∑_{k ∈ S ∩ N(i)} w_k` and `−1`; with the design `S` of Section 3
there are two assortments whose two equations are linearly independent, so the two unknowns
are identifiable.

**Formalization Note.**
* The scale `c = c_{N(i)} > 0` is arbitrary, `w_k = v_k / c` for `k ∈ N(i)`, and the weight of
  `j` on the same scale is `log w_j = log v_j − λ_{N(i)} log c` (the paper normalizes `c = 1`,
  so `log w_j = log v_j`).
* "Offered" means `S` meets `N(i)` and contains `j`; the identity is stated for every such
  `S ⊆ [n]`.
* The identity (first conjunct) holds with no further hypothesis, as printed ("for any
  offered assortment S"). The existence part ("under Assumptions 12 and 15") assumes
  `|N(i)| ≥ 2` in place of the printed Assumptions 12 and 15. The printed
  Assumption 15 implies it: a singleton nest `{i}` lies inside the proper design assortment
  `S_{ℓ,−σ_ℓ(j)}` (`σ_ℓ(i) ≠ σ_ℓ(j)`) while its parent is offered only partially, and the two
  quantities of Assumption 15 then coincide for every parameter value. So the statement covers
  every instance of the printed lemma. (For a singleton nest the coefficient
  `log ∑_{k ∈ S ∩ N(i)} w_k` is the same for every offered `S`, so the conclusion would fail
  without this premise.)
* The two assortments are drawn from `S ∪ {[n]}` and are offered; independence is `det ≠ 0` of
  the `2 × 2` coefficient matrix, identifiability is uniqueness of the solution. -/
theorem lemma_20 {n m L b : ℕ} (σ : Fin n → Fin L → Fin b) (hσ : IsEncoding σ)
    (T : DLevelNL n m) (i j : Fin n)
    (hsib : T.parNode (T.parItem i) = some (T.parItem j))
    (hi : T.IsItemLevel (T.parItem i)) :
    (∀ c : ℝ, 0 < c → ∀ S : Finset (Fin n), (T.leaves (T.parItem i) ∩ S).Nonempty → j ∈ S →
      Real.log (T.nestProb S (T.parItem i) / T.phi j S) =
        T.lam (T.parItem i) * Real.log (∑ k ∈ S ∩ T.leaves (T.parItem i), T.v k / c) -
        (Real.log (T.v j) - T.lam (T.parItem i) * Real.log c)) ∧
    (2 ≤ (T.leaves (T.parItem i)).card →
     ∃ S₁ ∈ insert Finset.univ (design σ), ∃ S₂ ∈ insert Finset.univ (design σ),
        (∀ S ∈ ({S₁, S₂} : Finset (Finset (Fin n))),
          (T.leaves (T.parItem i) ∩ S).Nonempty ∧ j ∈ S) ∧
        ∀ c : ℝ, 0 < c →
          let A : Finset (Fin n) → ℝ := fun S =>
            Real.log (∑ k ∈ S ∩ T.leaves (T.parItem i), T.v k / c)
          let y : Finset (Fin n) → ℝ := fun S =>
            Real.log (T.nestProb S (T.parItem i) / T.phi j S)
          Matrix.det !![A S₁, -1; A S₂, -1] ≠ 0 ∧
          ∀ x₁ x₂ : ℝ, (∀ S ∈ ({S₁, S₂} : Finset (Finset (Fin n))), y S = x₁ * A S - x₂) →
            x₁ = T.lam (T.parItem i) ∧
            x₂ = Real.log (T.v j) - T.lam (T.parItem i) * Real.log c) := by sorry

end ExpAssortNest

-- Prove2me | Theorems.hex_3a.hex_32.Thm_ExpAssortNest_theorem_7
-- name    : ExpAssortNest.theorem_7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:26:20.482046+00:00
-- url     : https://prove2.me/theorems/3a3220ed-36a3-5d0c-b2bf-68cffc1e38ab
-- title:
--   Theorem 7 — Algorithm 1 on the Section 3 design recovers the nests exactly
-- statement:
--   Let $S$ be the experiment design of Section 3 (any base $b\ge2$, $L=\lceil\log_b n\rceil$, any injective encoding) and let a Nested Logit model with outside option satisfy Assumptions 1 and 4. Run Algorithm 1 on the boost factors computed from the exact choice probabilities on $S\cup\{[n]\}$, processing the design in any order. Then the returned matrix satisfies $E[i,j]=\mathbf 1(N(i)=N(j))$ for all $i\neq j$.
--
--   Differences from the source:
--   - generalization: the algorithm runs `for S ∈ S` in an unspecified order → any list whose members are exactly the design's assortments (any order, repetitions allowed); reason: every processing order of the design is one such list, so the source's run is an instance
--   - encoding: items [n] = {1,…,n}, outside option 0, digit positions ℓ = 1..L, digits 0..b−1, adjacency entries in {0, 1, null} → Fin n, none : Option (Fin n), Fin L, Fin b, Option Bool (none = null); reason: Lean convention; same instances
--   - encoding: λ_N = 0 nests carry a nest-level preference weight v_N (positivity implicit: it is a preference weight) → field vNest_pos: v_N > 0 for nests with λ_N = 0; reason: only excludes v_N ≤ 0, for which φ(·,[n]) is not a probability or BF(i,S) divides by 0
-- source:
--   Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest Identification, arXiv:2602.16137v2, Theorem 7, p. 13

import Mathlib
import Definitions.hex_64.hex_b3.Def_ExpAssortNest_Design
import Definitions.hex_6d.hex_d7.Def_ExpAssortNest_NestedLogit
import Definitions.hex_fd.hex_17.Def_ExpAssortNest_BoostFactor
import Definitions.hex_37.hex_2f.Def_ExpAssortNest_Identifiability
import Definitions.hex_66.hex_4f.Def_ExpAssortNest_GeneralPosition
import Definitions.hex_fe.hex_15.Def_ExpAssortNest_Algorithm1

namespace ExpAssortNest

/-- **Theorem 7** (Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest
Identification, arXiv:2602.16137v2, Theorem 7, p. 13). Let `S` be the experiment design of
Section 3 and suppose the true market shares `φ(i, S)` are observed for all `S ∈ S ∪ {[n]}` and
`i ∈ S ∪ {0}`. Under Assumptions 1 and 4, the matrix `E` returned by Algorithm 1 satisfies
`E[i, j] = 1(N(i) = N(j))` for all `i ≠ j`.

**Formalization Note.**
* The design is `design σ` for any base `b ≥ 2`, `L = ⌈log_b n⌉` and injective encoding `σ`
  (`IsEncoding σ`); the model is any `NestedLogit n` (outside option, `λ_N ∈ [0, 1]`, the
  `λ_N = 0` nest weight). Assumption 4 is imposed on `design σ`.
* Algorithm 1 is run on the boost-factor table `M.bf` computed from the exact choice
  probabilities; it reads `BF(x, S)` only for processed `S` and `x ∈ S ∪ {0}`.
* `order` is any list whose members are exactly the assortments of the design (any processing
  order, repetitions allowed); the paper processes `S` in an unspecified order.
* `some (decide p)` encodes the entry `1(p)` (`some true` = 1, `some false` = 0). -/
theorem theorem_7 {n L b : ℕ} (σ : Fin n → Fin L → Fin b) (hσ : IsEncoding σ)
    (M : NestedLogit n) (h1 : M.Identifiable) (h4 : M.GeneralPosition (design σ))
    (order : List (Finset (Fin n))) (horder : ∀ S, S ∈ order ↔ S ∈ design σ) :
    ∀ i j : Fin n, i ≠ j →
      algorithm1 M.bf order i j = some (decide (M.nest i = M.nest j)) := by sorry

end ExpAssortNest

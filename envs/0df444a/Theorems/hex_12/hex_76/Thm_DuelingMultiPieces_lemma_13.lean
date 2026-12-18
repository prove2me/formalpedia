-- Prove2me | Theorems.hex_12.hex_76.Thm_DuelingMultiPieces_lemma_13
-- name    : DuelingMultiPieces.lemma_13
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:44:54.117505+00:00
-- url     : https://prove2.me/theorems/12767baa-b2e4-5468-8419-b7c5d9077bec
-- title:
--   Lemma 13 — a distinguishing k-cut costs Alice 1/(6k)
-- statement:
--   Let $k\ge2$, $z\in[5/6,11/12]$, $w\in(0,1/48]$ and let Alice's density be uniform. If the alternating partition of a cut vector $x$ distinguishes $z$ via bin $j$ (a Bob with density $\sigma^k_{w;z}$ weakly prefers bin $j$, a Bob with density $\sigma^k_0$ weakly prefers the other bin, and the two Bobs are not both indifferent) and Bob takes the piece preferred by $\sigma^k_0$, then Alice's payoff, her value of bin $j$, is at most $2/3-1/(6k)$.
--
--   Differences from the source:
--   - reading: 'a k-cut distinguishes z' (Definition 3: the two Bobs 'prefer different pieces') → σ^k_{w;z} weakly prefers bin j, σ^k_0 weakly prefers the other bin, and the two Bobs are not both indifferent; reason: Definition 3 does not fix ties; this contains the strict reading, and the proof (p. 48) uses only V^{σ0}(B) ≤ 1/2 ≤ V^{σ_{w;z}}(B) for the σ_{w;z}-preferred piece B and a cut in the spike, which exists once V^{σ0}(B) ≠ V^{σ_{w;z}}(B); two Bobs both indifferent are excluded because they prefer no piece (and with them the lemma fails: k = 2, cuts (0.15, 0.15 + 2/3), z = 11/12, w = 1/48)
--   - encoding: k-cut (k unrestricted in the lemma's sentence) → k ≥ 2; reason: σ^k_0 and σ^k_{w;z} are defined only for k ≥ 2 (Definition 2, p. 43)
--   - encoding: k cuts and any grouping of the k+1 intervals into two pieces → the alternating partition of a cut vector 0 ≤ x_1 ≤ … ≤ x_k ≤ 1 (kCutGame k); reason: the paper's own convention, without loss of generality (p. 8): fewer cuts by repeating points
-- source:
--   Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Lemma 13, p. 48

import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model
import Definitions.hex_e2.hex_7a.Def_DuelingMultiPieces_SpikedDensities

namespace DuelingMultiPieces

open MeasureTheory Set

/-- **Lemma 13** (Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Lemma 13, p. 48). Let `z ∈ [5/6, 11/12]` and `w ∈ (0, 1/48]`. Suppose
Alice's value density is the uniform `v_A(x) = 1`. If a k-cut distinguishes `z`, then Alice's
payoff is at most `2/3 − 1/(6k)` if Bob takes the piece preferred by `σ^k_0`.

**Formalization Note.** `k ≥ 2` (Definition 2 is for `k ≥ 2`). A k-cut is a cut vector `x` with
its alternating partition. "Distinguishes" is Definition 3 (`Distinguishes k w z x j`: `σ^k_{w;z}`
weakly prefers bin `j`, `σ^k_0` weakly prefers the other bin, and the two Bobs are not both
indifferent); Bob takes the bin preferred by `σ^k_0`, so Alice's payoff is her (uniform) value of
bin `j`. -/
theorem lemma_13 (k : ℕ) (hk : 2 ≤ k) (z w : ℝ) (hz : z ∈ Icc (5 / 6 : ℝ) (11 / 12))
    (hw : w ∈ Ioc (0 : ℝ) (1 / 48)) (x : CutVec k) (j : Fin 2) (hx : Distinguishes k w z x j) :
    pieceValue (fun _ => 1) (altPiece x.1 j) ≤ 2 / 3 - 1 / (6 * (k : ℝ)) := by sorry

end DuelingMultiPieces

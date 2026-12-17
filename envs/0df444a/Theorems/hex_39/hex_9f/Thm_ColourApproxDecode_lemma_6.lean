-- Prove2me | Theorems.hex_39.hex_9f.Thm_ColourApproxDecode_lemma_6
-- name    : ColourApproxDecode.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:24.527476+00:00
-- url     : https://prove2.me/theorems/399fe824-536c-5560-87b2-84d52f9417e3
-- title:
--   Lemma 6 — a rhombus has at most $36(M+1)$ portal errors
-- statement:
--   Let $R$ be a rhombus at level $i$ ($0\le i\le\ell-2$) of the rhombus-tree, for any offset and $M$ a power of two. Then the number of portal errors for $R$ — level-$i$ portal errors having a node in $R$ — is at most $36(M+1)$.
--
--   Differences from the source:
--   - encoding: portal errors for R → level-i portal errors having a node in R (R at depth i+1, position (a, b)); reason: a portal error for R crosses R's boundary, so it has a node in R
--   - reading: level-i portal error = boundary error with all of its checks in level-i portal tiles (p. 5) → only the nodes of the error inside R₀ must lie in portal tiles; nodes outside R₀ are in no rhombus and unconstrained; reason: boundary convention at R₀'s outer boundary, from the paper: p. 5 says that when a rhombus has fewer than M tiles per side 'all boundary errors are portal errors', and the proof of Lemma 10 (p. 9) says a rhombus with a forbidden error has M + 1 portal tiles per side; under the literal reading an error crossing R₀'s outer boundary would be forbidden for every M (e.g. L = 4, M = 64, offset (−1,−1), the down face at (−2,2)), and Lemma 10's bound 11L/(3·2^i·M) < 1 would then fail
-- source:
--   Mark Walters, Approximately Decoding the Colour Code, arXiv:2606.18035v1, Lemma 6, p. 6

import Mathlib
import Definitions.hex_7d.hex_18.Def_ColourApproxDecode_RhombusTree

set_option autoImplicit false

namespace ColourApproxDecode

open Classical in
/-- **Lemma 6** (arXiv:2606.18035v1, p. 6). Let `R` be a rhombus at level `i` (`0 ≤ i ≤ ℓ - 2`,
depth `i + 1`, position `(a, b)`) of the rhombus-tree for any offset. Then the number of portal
errors for `R` (level-`i` portal errors having a node in `R`) is at most `36(M + 1)`. -/
theorem lemma_6 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (o : ℤ × ℤ) (M : ℕ) (hM : IsPow2 M) (i : ℕ)
    (hi : i + 2 ≤ ℓ) (a b : ℤ) (ha : 0 ≤ a ∧ a < 2 ^ (i + 1)) (hb : 0 ≤ b ∧ b < 2 ^ (i + 1)) :
    ((trisMeeting (rhombusNodes ℓ o (i + 1) a b)).filter
      (fun t => IsPortalErr ℓ o M i t)).card ≤ 36 * (M + 1) := by sorry

end ColourApproxDecode

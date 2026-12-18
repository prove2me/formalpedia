-- Prove2me | Theorems.hex_1d.hex_08.Thm_ColourApproxDecode_lemma_3
-- name    : ColourApproxDecode.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:02.247181+00:00
-- url     : https://prove2.me/theorems/1d08cab4-7532-59e7-ab53-9272de9012d7
-- title:
--   Lemma 3 — the dynamic program finds a minimum weight $M$-portal respecting error-set, examining at most $L^2 2^{72(M+1)}$ configurations
-- statement:
--   Given any $R_0$ (any offset, $L=2^\ell$) and any $M$ (a power of two), there is an algorithm — the dynamic program of Section 4 — that, for any syndrome $S$, finds a minimum weight $M$-portal respecting error-set generating $S$ and takes time at most $L^2\,2^{72(M+1)}$.
--
--   In Lean: (i) if some $M$-portal respecting error-set with all its faces inside $R_0$ generates $S$, the program returns one such set of weight at most that of every such set, and whatever it returns is such a set; (ii) the number of configurations the program examines over the whole rhombus-tree is at most $L^2\,2^{72(M+1)}$.
--
--   Differences from the source:
--   - reading: error-sets (Lemma 3) → error-sets whose faces all have their nodes in R₀; excluded case: portal-respecting sets using faces outside R₀; reason: the dynamic program only searches inside R₀ (p. 4: no error of a minimum weight error-set crosses the boundary of R₀; Lemma 14), and Lemma 4's companion clause and Lemma 14 put the sets compared with it inside R₀
--   - reading: takes time at most L²2^{72(M+1)} → the number of configurations examined (dpCount) is at most L²·2^{72(M+1)}; reason: the paper's own unit (p. 7: 'this takes time 2^18'; p. 8: 'bounded above by the number of possible interior boundary configurations'); the RAM cost of one evaluation carries polylogarithmic overhead the paper does not count
--   - encoding: there is an algorithm A → the dynamic program of Section 4 written as a Lean function (recursion over the tree; caching changes no value), ties broken arbitrarily; reason: the lemma is proved by exhibiting exactly this algorithm
--   - generalization: any R₀ (offset in [−L] × [−L]) → any offset o ∈ ℤ × ℤ; reason: nothing in the statement or proof uses the range of the offset; the paper's offsets are instances
-- source:
--   Mark Walters, Approximately Decoding the Colour Code, arXiv:2606.18035v1, Lemma 3, p. 5

import Mathlib
import Definitions.hex_ba.hex_12.Def_ColourApproxDecode_DynamicProgram

set_option autoImplicit false

namespace ColourApproxDecode

/-- **Lemma 3** (arXiv:2606.18035v1, p. 5; proof in Section 4, pp. 7-8). Fix `L = 2^ℓ`, any offset
of `R₀` and any `M` (a power of two). For every syndrome `S`, the dynamic program of Section 4
finds a minimum weight `M`-portal respecting error-set inside `R₀` generating `S` (it returns one
whenever one exists, and whatever it returns is one), and the number of configurations it examines
is at most `L² · 2^{72(M+1)}`. -/
theorem lemma_3 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (o : ℤ × ℤ) (M : ℕ) (hM : IsPow2 M) :
    (∀ S : Finset Node,
      (∀ E : Finset Tri, IsPortalFeasible ℓ o M S E →
        ∃ Estar : Finset Tri, dpSolve ℓ o M S = some Estar ∧
          IsPortalFeasible ℓ o M S Estar ∧ Estar.card ≤ E.card) ∧
      (∀ Estar : Finset Tri, dpSolve ℓ o M S = some Estar → IsPortalFeasible ℓ o M S Estar)) ∧
    dpCount ℓ o M ≤ (2 ^ ℓ) ^ 2 * 2 ^ (72 * (M + 1)) := by sorry

end ColourApproxDecode

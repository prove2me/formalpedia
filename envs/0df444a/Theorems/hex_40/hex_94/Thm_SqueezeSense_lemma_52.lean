-- Prove2me | Theorems.hex_40.hex_94.Thm_SqueezeSense_lemma_52
-- name    : SqueezeSense.lemma_52
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:31.599374+00:00
-- url     : https://prove2.me/theorems/4094e83b-f934-5f4b-b443-3d75109db707
-- title:
--   Lemma 52 — $25T$ uniform strings span $\mathbb F_2^T$ with probability $\ge\sqrt{3/4}$
-- statement:
--   Let $T\in\mathbb N_+$. The probability that $25T$ bit strings sampled independently and uniformly from $\{0,1\}^T$ contain $T$ linearly independent strings (over $\mathbb F_2$) is at least $\sqrt{3/4}$.
--
--   Differences from the source:
--   - encoding: probability over 25T independent uniform strings that they contain T linearly independent strings → fraction of all (𝔽₂^T)^{25T} tuples whose span has dimension T; reason: uniform independent sampling is counting; containing T independent vectors ⇔ spanning 𝔽₂^T
-- source:
--   arXiv:2609.38678v1, Lemma 52, p. 104

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 52: for `T ≥ 1`, `25T` independent uniformly random strings in `{0,1}^T = 𝔽₂^T` contain `T`
linearly independent strings (i.e. span `𝔽₂^T`) with probability at least `√(3/4)`. -/
theorem lemma_52 (T : ℕ) (hT : 1 ≤ T) :
    Real.sqrt (3 / 4) ≤
      ((Finset.univ.filter fun xs : Fin (25 * T) → Fin T → ZMod 2 =>
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range xs)) = T).card : ℝ) /
        (2 : ℝ) ^ (25 * T * T) := by sorry

end SqueezeSense

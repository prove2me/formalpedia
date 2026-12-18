-- Prove2me | Theorems.hex_25.hex_31.Thm_IdentifyControl_lemma_3_4
-- name    : IdentifyControl.lemma_3_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:55:12.326218+00:00
-- url     : https://prove2.me/theorems/2531f0a5-83fc-573c-9288-26cb88f8b3d1
-- title:
--   Lemma 3.4 — a non-convex cost function on convex $X$ admits no controlling set
-- statement:
--   Let $X\subseteq\mathbb R^E$ be non-empty and convex, and let $\mathcal C$ contain a function $\tilde c:X\to\mathbb R$ that is not convex on $X$. Then no $S\subseteq E$ is controlling for $(X,\mathcal C)$.
--
--   Differences from the source:
--   - encoding: cost functions c : X → ℝ and tolls γ ∈ ℝ^S → functions (E → ℝ) → ℝ of which only the values on X are used, and γ : E → ℝ of which only the coordinates in S enter the objective; reason: every function on X extends to ℝ^E and every class used depends only on values on X; same instances
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, Lemma 3.4, p. 8 (PDF 9)

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling

set_option autoImplicit false

namespace IdentifyControl

/-- **Lemma 3.4** (Klimm and Matuschke, arXiv:2602.16311v1, Lemma 3.4, p. 8 (PDF 9)). Let
`X ⊆ ℝ^E` be convex and let `C` contain a non-convex function `c̃ : X → ℝ`. Then there is no
controlling set for `(X, C)`.

**Formalization Note** `X` is non-empty (standing assumption, §2, p. 5 (PDF 6)). "Non-convex" is
`¬ ConvexOn ℝ X c̃`, which depends only on the values of `c̃` on `X`. -/
theorem lemma_3_4 {E : Type} [Fintype E] (X : Set (E → ℝ)) (hne : X.Nonempty) (hX : Convex ℝ X)
    (C : Set ((E → ℝ) → ℝ)) (hC : ∃ c ∈ C, ¬ ConvexOn ℝ X c) :
    ∀ S : Finset E, ¬ IsControlling X C S := by sorry

end IdentifyControl

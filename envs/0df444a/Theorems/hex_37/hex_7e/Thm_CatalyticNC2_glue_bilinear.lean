-- Prove2me | Theorems.hex_37.hex_7e.Thm_CatalyticNC2_glue_bilinear
-- name    : CatalyticNC2.glue_bilinear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T08:05:00.066928+00:00
-- url     : https://prove2.me/theorems/377e3c86-862f-5c7f-a25b-d3e1cadaebd7
-- title:
--   Gluing $\star$ is bilinear over $\mathbb{F}_2$
-- statement:
--   This is the second of the three properties of the gluing operation on tables.
--
--   Fix $w$ positions and $W$ states, let $A$ and $B$ be sets of positions, and let $P$, $P'$, $Q$, $Q'$ be tables over $\mathbb{F}_2$. With the gluing taken along the internal junctions of $A$ and $B$,
--
--   $$(P+P')\star Q=P\star Q+P'\star Q\qquad\text{and}\qquad P\star(Q+Q')=P\star Q+P\star Q'.$$
--
--   Since the scalars are $\mathbb{F}_2$, additivity in each argument is bilinearity. It is the step that expands the pivot operator on shifted masks into mask and true-table terms.
--
--   **Formalization Note** No disjointness or support hypothesis is needed, so none is assumed.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 5, Section 3, paragraph "Gluing tables along shared boundaries", property 2

import Mathlib
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables

namespace CatalyticNC2

theorem glue_bilinear {w W : ℕ} (A B : Finset (Fin w))
    (P P' Q Q' : Table w W) :
    glue A B (P + P') Q = glue A B P Q + glue A B P' Q ∧
      glue A B P (Q + Q') = glue A B P Q + glue A B P Q' := by sorry

end CatalyticNC2

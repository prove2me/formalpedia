-- Prove2me | Theorems.hex_3f.hex_03.Thm_DeliberationMatching_lemma_5_5
-- name    : DeliberationMatching.lemma_5_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:31:55.871497+00:00
-- url     : https://prove2.me/theorems/3f03154d-4b6e-5594-9fba-29bb420bcfcb
-- title:
--   Lemma 5.5 — $\max\{A+x,B+y,C+x+y\}$ is submodular
-- statement:
--   For all real $A,B,C$ the function $H(x,y)=\max\{A+x,B+y,C+x+y\}$ is submodular: $H(x_1,y_1)+H(x_2,y_2)\le H(x_1,y_2)+H(x_2,y_1)$ whenever $x_1\le x_2$ and $y_1\le y_2$.
--
--   Differences from the source: none.
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Lemma 5.5, p. 15 (PDF 17)

import Mathlib
import Definitions.hex_9c.hex_e7.Def_DeliberationMatching_Submodular

set_option autoImplicit false

namespace DeliberationMatching

/-- **Lemma 5.5** (arXiv:2511.00986v2, p. 15): for all real `A`, `B`, `C`, the function
`H(x, y) = max{A + x, B + y, C + x + y}` is submodular (Definition 5.4). -/
theorem lemma_5_5 (A B C : ℝ) :
    IsSubmodular (fun x y => max (max (A + x) (B + y)) (C + x + y)) := by sorry

end DeliberationMatching

-- Prove2me | Theorems.hex_1d.hex_91.Thm_LefebvreVariations_diophantine_one_three_eight_unique_extension
-- name    : LefebvreVariations.diophantine_one_three_eight_unique_extension
-- status  : Open
-- author  : @Secousses
-- created : 2026-11-27T07:34:11.224447+00:00
-- url     : https://prove2.me/theorems/1d91864d-4951-50d2-855a-f154cc16fe59
-- title:
--   Lefebvre's variations, No. 322 — on a theme by Dujella: the only d extending the Diophantine triple {1, 3, 8} to a quadruple is 120
-- statement:
--   $$d\in\mathbb N,\ d>0,\ d\notin\{1,3,8\},\ d+1,\ 3d+1,\ 8d+1\ \text{all squares}\ \Longrightarrow\ d=120 .$$
--
--   A set of positive integers is a Diophantine tuple if the product of any two distinct elements plus one is a perfect square. Fermat found the quadruple $\{1,3,8,120\}$, and Euler asked whether Diophantine quintuples exist. For the triple $\{1,3,8\}$ the statement says that $120$ is the only possible fourth element: since $1\cdot d+1$, $3d+1$, $8d+1$ must be squares, this is a pair of simultaneous Pell equations, solved by Baker and Davenport with linear forms in logarithms and a reduction. In particular $\{1,3,8,120\}$ extends to no quintuple.
--
--   **Formalization Note** The three hypotheses \`e1, e3, e8\` are the conditions \`a i * a j + 1 = r ^ 2\` of the platform problem \`no_diophantine_quintuple\` between the new element \`d\` and \`1, 3, 8\`, over \`ℕ\`; \`d ≠ 1, 3, 8\` and \`0 < d\` keep the elements positive and distinct. The conclusion \`d = 120\` is attained, since \`121, 361, 961\` are squares.
--
--   **Why this is a variation.** Honest status: the platform problem no_diophantine_quintuple is open on the platform, but the Diophantine quintuple conjecture is solved in the literature (He, Togbe and Ziegler, 2019), and the statement here (Baker and Davenport, 1969) is a classical theorem that is a much older special case of it. It is a variation of that problem in that a quintuple containing the Fermat triple {1, 3, 8} would need a fourth element d, and the statement says d = 120 is forced, so {1, 3, 8, 120} cannot be extended. The theme author "Dujella" was chosen by the scout for the Diophantine-tuples area (Dujella's work on the quintuple problem); it is not a claim that Dujella proved this. No formal link to the general problem is claimed.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   A. Baker and H. Davenport, 'The equations 3x^2 - 2 = y^2 and 8x^2 - 7 = z^2', Quart. J. Math. Oxford Ser. (2) 20 (1969), 129-137 (citation and the result checked by web search). The Diophantine quintuple conjecture itself was proved by B. He, A. Togbe and V. Ziegler, 'There is no Diophantine quintuple', Trans. Amer. Math. Soc. 371 (2019), 6665-6709 (checked by web search). Checked numerically here: solving the Pell equation b^2 - 3a^2 = -2 for a up to about 10^117 and testing 8(a^2-1)+1, the only d is 120.

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

/-- Baker–Davenport (1969): the only positive integer `d` outside `{1, 3, 8}` such that `{1, 3, 8, d}` is a Diophantine quadruple (the product of any two distinct elements plus one is a perfect square) is `d = 120`. In particular the Fermat quadruple `{1, 3, 8, 120}` extends to no Diophantine quintuple: this is the platform problem `no_diophantine_quintuple` (same condition `a i * a j + 1 = r ^ 2` on distinct positive naturals) restricted to quintuples containing `{1, 3, 8}`.
Source: A. Baker and H. Davenport, "The equations 3x^2 - 2 = y^2 and 8x^2 - 7 = z^2", Quart. J. Math. Oxford Ser. (2) 20 (1969), 129–137 (cited from memory). -/
theorem diophantine_one_three_eight_unique_extension (d : ℕ) (hd : 0 < d)
    (h1 : d ≠ 1) (h3 : d ≠ 3) (h8 : d ≠ 8)
    (e1 : ∃ r : ℕ, 1 * d + 1 = r ^ 2)
    (e3 : ∃ r : ℕ, 3 * d + 1 = r ^ 2)
    (e8 : ∃ r : ℕ, 8 * d + 1 = r ^ 2) : d = 120 := by
  sorry

end LefebvreVariations

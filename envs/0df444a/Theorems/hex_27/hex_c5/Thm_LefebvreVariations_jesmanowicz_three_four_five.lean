-- Prove2me | Theorems.hex_27.hex_c5.Thm_LefebvreVariations_jesmanowicz_three_four_five
-- name    : LefebvreVariations.jesmanowicz_three_four_five
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:15:50.608803+00:00
-- url     : https://prove2.me/theorems/27c526f5-286c-4ff7-b9c1-61a9b7e37bcb
-- title:
--   Lefebvre's variations, No. 281 — on a theme by Jeśmanowicz: the equation 3^x + 4^y = 5^z has only the solution x = y = z = 2
-- statement:
--   For all positive integers $x,y,z$,
--   $$ 3^x+4^y=5^z \;\Longrightarrow\; x=y=z=2 .$$
--
--   This is Jeśmanowicz's conjecture (for a primitive Pythagorean triple $a^2+b^2=c^2$ the equation $a^x+b^y=c^z$ has only the solution $x=y=z=2$) played at the first triple $(a,b,c)=(3,4,5)$. This case is a classical theorem of Sierpiński (1955/56), so the statement is true; it is the base case from which the other triples are attacked.
--
--   **Formalization Note** Natural-number exponents with $1\le x,y,z$, exactly as in the parent `jesmanowicz_conjecture` with $(a,b,c)=(3,4,5)$ substituted; $3^2+4^2=5^2$ shows the conclusion is attained. All arithmetic is in `ℕ`; there is no subtraction or division, so no junk values.
--
--   **Why this is a variation.** A variation of the open platform problem jesmanowicz_conjecture: the conjecture at its first Pythagorean triple (3,4,5), stated in the parent's own form with a,b,c substituted. The case is Sierpinski's classical theorem (so the statement is true); it is the smallest instance of the parent and the template for the other triples. No formal link to the parent is claimed beyond this specialisation.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   W. Sierpiński, On the equation 3^x+4^y=5^z, Wiadom. Mat. 1 (1955/56), 194-195 (cited from memory; attribution confirmed by web search, bibliographic details not re-checked). Jeśmanowicz's conjecture: L. Jeśmanowicz, Several remarks on Pythagorean numbers, Wiadom. Mat. 1 (1955/56), 196-202 (cited from memory). Statement is the platform parent jesmanowicz_conjecture at (a,b,c)=(3,4,5); a bounded search x,y,z<80 in Python finds only (2,2,2).

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations
theorem jesmanowicz_three_four_five :
    ∀ x y z : ℕ, 1 ≤ x → 1 ≤ y → 1 ≤ z →
      3 ^ x + 4 ^ y = 5 ^ z → x = 2 ∧ y = 2 ∧ z = 2 := by sorry
end LefebvreVariations

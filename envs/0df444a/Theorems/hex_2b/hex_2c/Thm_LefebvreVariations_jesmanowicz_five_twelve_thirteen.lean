-- Prove2me | Theorems.hex_2b.hex_2c.Thm_LefebvreVariations_jesmanowicz_five_twelve_thirteen
-- name    : LefebvreVariations.jesmanowicz_five_twelve_thirteen
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:16:15.563548+00:00
-- url     : https://prove2.me/theorems/2b2cbd02-52ae-4346-8f9b-03062651386d
-- title:
--   Lefebvre's variations, No. 283 — on a theme by Jeśmanowicz: the equation 5^x + 12^y = 13^z has only the solution x = y = z = 2
-- statement:
--   For all positive integers $x,y,z$,
--   $$ 5^x+12^y=13^z \;\Longrightarrow\; x=y=z=2 .$$
--
--   This is Jeśmanowicz's conjecture for the primitive Pythagorean triple $(5,12,13)$, the second triple after $(3,4,5)$. The case is known to hold (Jeśmanowicz, 1956, and in the stronger form $(5n)^x+(12n)^y=(13n)^z$ by Deng and Cohen, 1998), so the statement is true.
--
--   **Formalization Note** Natural-number exponents with $1\le x,y,z$, exactly as in the parent `jesmanowicz_conjecture` with $(a,b,c)=(5,12,13)$; $5^2+12^2=13^2$ attains the conclusion. Only `ℕ` addition and powers are involved, so there are no junk values.
--
--   **Why this is a variation.** A variation of the open platform problem jesmanowicz_conjecture: the conjecture at the second primitive Pythagorean triple (5,12,13), in the parent's own form with a,b,c substituted. The case is a known theorem (Jesmanowicz 1956; Deng-Cohen 1998), so the statement is true and a prover can attack it with the standard exponential-Diophantine toolkit. No formal link to the parent is claimed beyond this specialisation.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   M. Deng and G. L. Cohen, On the conjecture of Jesmanowicz concerning Pythagorean triples, Bull. Austral. Math. Soc. 57 (1998), 515-524 (proves the conjecture for (3,4,5),(5,12,13),(7,24,25),(9,40,41),(11,60,61); title and result confirmed by web search, volume/pages cited from memory). L. Jeśmanowicz, Several remarks on Pythagorean numbers, Wiadom. Mat. 1 (1955/56), 196-202 (cited from memory). Python search x,y,z<80 finds only (2,2,2).

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations
theorem jesmanowicz_five_twelve_thirteen :
    ∀ x y z : ℕ, 1 ≤ x → 1 ≤ y → 1 ≤ z →
      5 ^ x + 12 ^ y = 13 ^ z → x = 2 ∧ y = 2 ∧ z = 2 := by sorry
end LefebvreVariations

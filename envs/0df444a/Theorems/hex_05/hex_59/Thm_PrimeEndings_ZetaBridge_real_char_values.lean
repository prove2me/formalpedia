-- Prove2me | Theorems.hex_05.hex_59.Thm_PrimeEndings_ZetaBridge_real_char_values
-- name    : PrimeEndings.ZetaBridge.real_char_values
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T17:27:41.524672+00:00
-- url     : https://prove2.me/theorems/05597a5e-0f79-589f-a49e-31ae2a03179c
-- title:
--   The real nontrivial character mod 10 is -1 on endings 3 and 7 and +1 on 9
-- statement:
--   Here $\chi$ is a Dirichlet character modulo $10$ with values in $\mathbb{C}$, evaluated at the residue of $n$ in $\mathbb{Z}/10\mathbb{Z}$.
--
--   If $\chi^{2}=1$ and $\chi$ is not the trivial character, then
--   $$
--   \chi(3)=-1,\qquad \chi(7)=-1,\qquad \chi(9)=1 .
--   $$
--
--   Because $3$ is a primitive root modulo $10$ (its powers end in $3,9,7,1$), a character is fixed by its value at $3$; a real nontrivial one must have $\chi(3)=-1$, and then $\chi(7)=\chi(3)^{3}$ and $\chi(9)=\chi(3)^{2}$.
-- source:
--   Bridge between the accepted last-digit theorems PrimeEndings.Digits.* (pow_four_ending, primitive_roots_ten) and Dirichlet characters mod 10; classical: the unit group mod 10 is cyclic of order 4 (phi(10) = 4), see any text on Dirichlet characters, e.g. Apostol, Introduction to Analytic Number Theory, ch. 6

import Mathlib

namespace PrimeEndings.ZetaBridge
theorem real_char_values (χ : DirichletCharacter ℂ 10) (h2 : χ ^ 2 = 1) (hne : χ ≠ 1) :
    χ 3 = -1 ∧ χ 7 = -1 ∧ χ 9 = 1 := by sorry
end PrimeEndings.ZetaBridge

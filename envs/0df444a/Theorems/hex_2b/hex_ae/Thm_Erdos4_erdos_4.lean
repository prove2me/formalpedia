-- Prove2me | Theorems.hex_2b.hex_ae.Thm_Erdos4_erdos_4
-- name    : Erdos4.erdos_4
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T21:31:25.028763+00:00
-- url     : https://prove2.me/theorems/2baee832-7821-5d47-97dd-a70c0b55ee75
-- title:
--   Erdős Problem 4: arbitrarily large normalized prime gaps
-- statement:
--   For every real constant $C>0$, prove that there are infinitely many indices $n$ for which
--
--   $$
--   p_{n+1}-p_n>
--   C\frac{(\log n)(\log\log n)(\log\log\log\log n)}{(\log\log\log n)^2}.
--   $$
--
--   This is the full every-positive-constant statement of Erdős Problem 4, preserving the real subtraction and coercions in Formal Conjectures. It is stronger than Rankin's statement, which requires the inequality for only one positive constant.
-- source:
--   https://github.com/google-deepmind/formal-conjectures/blob/dafc97c41c5b3807281840878d096534769e7876/FormalConjectures/ErdosProblems/4.lean

import Definitions.hex_d6.hex_7b.Def_Erdos4Core

namespace Erdos4

theorem erdos_4 : (∀ C > 0, Erdos4For C) := by
  sorry

end Erdos4

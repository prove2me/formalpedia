-- Prove2me | Theorems.hex_10.hex_b5.Thm_TCS500_Atlas_TCS7408
-- name    : TCS500.Atlas.TCS7408
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:42.200394+00:00
-- url     : https://prove2.me/theorems/10b5629e-824d-5b1d-b989-c2035ecbdf13
-- title:
--   Deciding pattern avoidance over a prescribed alphabet (TCS-7408)
-- statement:
--   Is the following set decidable: pairs (p,k), where p is a nonempty finite word of variables and k≥2, such that there exists an infinite word $w\in\{0,\ldots,k-1\}^{\mathbb N}$ containing no nonerasing substitution instance of p as a contiguous factor?
--
--   The input pattern is an explicitly written finite sequence of variable identifiers; only equality of identifiers matters. The integer k is encoded in binary. A nonerasing substitution maps every variable occurring in p to a nonempty finite word over the k-letter alphabet and extends to p by concatenation. Repeated occurrences of a variable receive the same word; different variables may receive the same word. A forbidden occurrence is an interval of consecutive positions in w whose word equals h(p) for some such substitution h. The infinite word is one-sided, indexed by the nonnegative integers, with no computability, morphic-generation or eventual-periodicity requirement. It may use fewer than k symbols.
--
--   Decidability asks for a single deterministic Turing machine that halts on every valid finite pair and answers yes exactly when such an infinite avoiding word exists. No running-time bound is imposed. The question fixes the available alphabet size as part of the instance; testing whether some unspecified finite alphabet permits avoidance is a different decision problem. Partial words with holes and abelian pattern occurrences are also outside this target.
--
--   Give a complete Lean-checked total decision procedure with equivalence to the stated infinite-word existence property, or a complete undecidability reduction whose outputs are valid pairs of the specified kind. A procedure that decides only avoidability over some finite alphabet, or verifies one proposed infinite construction, is insufficient.
-- source:
--   TCS-7408, Deciding pattern avoidance over a prescribed alphabet, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7408. Francine Blanchet-Sadri; Andrew Lohr Computing Depths of Patterns, §1 distinction between avoidability and k-avoidability; abstract for scope of the depth algorithm. https://www.numdam.org/item/10.1051/ita/2016014.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Automata.lean (AtlasA.TCS7408).

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

theorem TCS500.Atlas.TCS7408 :
    AtlasA.TCS7408 := by sorry

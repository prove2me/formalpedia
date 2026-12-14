-- Prove2me | Theorems.hex_09.hex_15.Thm_CatalyticNC2_ordC_balanced
-- name    : CatalyticNC2.ordC_balanced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:54:33.062233+00:00
-- url     : https://prove2.me/theorems/0915a88f-9047-55a4-bf00-97606daa299e
-- title:
--   The concrete listing is a balanced system of cyclic orders
-- statement:
--   This is the Balanced-Order Lemma for an explicitly given ordering.
--
--   Let $w\ge1$. For every $j\ge0$ and every set $X$ of positions in $\{0,\dots,w-1\}$ of size $2^{j+2}-1$ that is a union of at most $64$ physical intervals, the concrete listing of $X$ (the sorted listing, or the split listing when one interval holds more than half of $X$ and $X$ has $64$ right ends) enumerates $X$ without repetition, and each of its arcs of $2^{j+1}-1$ cyclically consecutive elements is again a union of at most $64$ physical intervals.
--
--   The Balanced-Order Lemma asserts that such an ordering exists; this statement provides one that a program can compute, which the source also requires.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 4, Lemma 2.1 (existence and canonical construction of the ordering)

import Mathlib
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_4c.hex_a4.Def_CatalyticNC2_OrderC

namespace CatalyticNC2

theorem ordC_balanced (w : ℕ) (hw : 0 < w) : IsBalancedSystem (ordC w hw) := by sorry

end CatalyticNC2

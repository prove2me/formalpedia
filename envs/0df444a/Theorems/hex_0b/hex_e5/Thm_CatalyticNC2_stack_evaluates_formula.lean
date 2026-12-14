-- Prove2me | Theorems.hex_0b.hex_e5.Thm_CatalyticNC2_stack_evaluates_formula
-- name    : CatalyticNC2.stack_evaluates_formula
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T08:27:50.697084+00:00
-- url     : https://prove2.me/theorems/0be5bc30-0ce3-5300-84fe-1d4afb34eb17
-- title:
--   Depth-first stack evaluation of a complete binary formula
-- statement:
--   This is the correctness of the left-to-right stack evaluation of a complete binary formula.
--
--   Let a complete binary formula of depth $b$ be given by its node operations and leaf values. Start with the empty stack and read the leaves $0,1,\dots,2^b-1$ in order; on reading leaf $i$, pop as many waiting left-child bits as $i$ has trailing binary ones, perform that many node evaluations bottom-up starting from the leaf bit, and push the result. After the last leaf the stack holds exactly one bit, the value of the root:
--
--   $$\text{final stack}=\bigl[\operatorname{val}(b,0)\bigr].$$
--
--   This is the ordered read-once branching program that the catalytic algorithm turns into a product of transition matrices.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 8 to 9, proof of Theorem 1, paragraph "Depth-b slabs as ordered branching programs" (stack evaluation)

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab

namespace CatalyticNC2

theorem stack_evaluates_formula (op : ℕ → ℕ → Bool → Bool → Bool) (leaf : ℕ → Bool) (b : ℕ) :
    (List.range (2 ^ b)).foldl (fun stack i => stackStep op i (leaf i) stack) [] =
      [formulaValue op leaf b 0] := by sorry

end CatalyticNC2

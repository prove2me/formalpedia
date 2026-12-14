-- Prove2me | Theorems.hex_30.hex_7a.Thm_CatalyticNC2_stateNum_facts
-- name    : CatalyticNC2.stateNum_facts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:43:18.442842+00:00
-- url     : https://prove2.me/theorems/307abb98-a5d1-5def-b3b5-5c52d150f286
-- title:
--   State numbers enumerate the $2^b$ stack states
-- statement:
--   Each of the $2^b$ stack states of a slab of depth $b$ is named by a state number, the padded stack read as a binary number. Then:
--
--   1. every state number is below $2^b$;
--   2. different states have different numbers;
--   3. every number below $2^b$ is the number of a state;
--   4. the empty stack $0^b$ has number $0$;
--   5. for $b\ge1$, the state $10^{b-1}$, whose only one is the bottom bit, has number $1$.
--
--   So a program can represent states by numbers below $2^b$, enumerate all states by counting, and recognise the two readout states.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 9, proof of Theorem 1, paragraph "Depth-b slabs as ordered branching programs" (states $0^b$ and $10^{b-1}$)

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
import Definitions.hex_ca.hex_02.Def_CatalyticNC2_Algorithm
import Definitions.hex_55.hex_a5.Def_CatalyticNC2_Layout
import Definitions.hex_08.hex_eb.Def_CatalyticNC2_StepNum

namespace CatalyticNC2

theorem stateNum_facts (b : ℕ) :
    (∀ q : Fin (2 ^ b), stateNum b q < 2 ^ b) ∧
    Function.Injective (stateNum b) ∧
    (∀ m, m < 2 ^ b → ∃ q : Fin (2 ^ b), stateNum b q = m) ∧
    stateNum b (stateEquiv b (fun _ => false)) = 0 ∧
    (1 ≤ b → stateNum b (stateEquiv b (fun k => decide (k.val = 0))) = 1) := by sorry

end CatalyticNC2

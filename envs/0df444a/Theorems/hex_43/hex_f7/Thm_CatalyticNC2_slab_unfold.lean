-- Prove2me | Theorems.hex_43.hex_f7.Thm_CatalyticNC2_slab_unfold
-- name    : CatalyticNC2.slab_unfold
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T08:27:26.170285+00:00
-- url     : https://prove2.me/theorems/43f711db-8f4b-5fdb-9338-3547b5c291fa
-- title:
--   Slab unfolding: a gate after $b$ more rounds is a depth-$b$ formula over the previous round
-- statement:
--   This is the unfolding of a gate through one slab of $b$ synchronous rounds.
--
--   Let $C$ be an explicit fan-in-2 circuit, $x$ an input, $v$ a gate number, and $t,b$ natural numbers. Write $\rho_s(g)$ for the bit held by gate $g$ after round $s$ of the synchronous simulation. Form the complete binary formula of depth $b$ whose node $(j,m)$ carries the gate $g_{j,m}$ reached from $v$ along the path given by the $b-j$ binary digits of $m$, with the operation of that gate (an input or constant gate returns its own value), and whose leaf $i$ has the value $\rho_t(g_{0,i})$. Then the root of this formula evaluates to the round-$(t+b)$ value of $v$:
--
--   $$\rho_{t+b}(v)=\operatorname{val}(b,0).$$
--
--   So the output of a slab of depth $b$ at a gate is a formula of $2^b$ formal leaves, each of which reads one gate value from the output round of the previous slab. Several leaves may read the same gate.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 8, proof of Theorem 1, paragraph "Depth-b slabs as ordered branching programs" (first paragraph)

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab

namespace CatalyticNC2

theorem slab_unfold (C : Circuit) (x : List Bool) (t b v : ℕ) :
    C.round x (t + b) v =
      formulaValue (slabOp C x b v) (fun i => C.round x t (slabGate C b v i)) b 0 := by sorry

end CatalyticNC2

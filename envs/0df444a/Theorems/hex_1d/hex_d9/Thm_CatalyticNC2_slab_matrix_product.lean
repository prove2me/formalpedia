-- Prove2me | Theorems.hex_1d.hex_d9.Thm_CatalyticNC2_slab_matrix_product
-- name    : CatalyticNC2.slab_matrix_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T08:28:15.798209+00:00
-- url     : https://prove2.me/theorems/1dd9f98a-10a3-5217-971d-f33b60ad58c3
-- title:
--   The formula value is the entry $(0^b,10^{b-1})$ of the product of $2^b$ transition matrices
-- statement:
--   This is the matrix-product form of the stack evaluation of a slab.
--
--   Let $b\ge 1$ and let a complete binary formula of depth $b$ be given by its node operations and leaf values $h_0,\dots,h_{2^b-1}$. For each leaf $i$ let $M_i(h_i)$ be the $2^b\times 2^b$ zero-one matrix over $\mathbb{F}_2$ of the transition that the stack evaluation makes on $b$-bit states when it reads leaf $i$ with bit $h_i$. Then the value of the formula is one fixed entry of the ordered product:
--
--   $$\bigl(M_0(h_0)\,M_1(h_1)\cdots M_{2^b-1}(h_{2^b-1})\bigr)_{0^b,\;10^{b-1}}=\operatorname{val}(b,0),$$
--
--   where $0^b$ is the state of the empty stack and $10^{b-1}$ is the state whose only one is the bottom bit.
--
--   Each factor depends on a single leaf bit, so it selects one of two fixed matrices and is affine in the vector of leaf bits. This is the form in which the pivot identity and the call schedule are applied to a slab.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 9, proof of Theorem 1, paragraph "Depth-b slabs as ordered branching programs" (last two paragraphs)

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab

namespace CatalyticNC2

theorem slab_matrix_product (op : ℕ → ℕ → Bool → Bool → Bool) (leaf : ℕ → Bool) (b : ℕ)
    (hb : 1 ≤ b) :
    ((List.range (2 ^ b)).map fun i => slabMatrix op b i (leaf i)).prod
        (fun _ => false) (fun k => decide (k.val = 0)) =
      if formulaValue op leaf b 0 then 1 else 0 := by sorry

end CatalyticNC2

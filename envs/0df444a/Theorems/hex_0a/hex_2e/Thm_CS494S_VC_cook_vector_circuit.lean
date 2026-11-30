-- Prove2me | Theorems.hex_0a.hex_2e.Thm_CS494S_VC_cook_vector_circuit
-- name    : CS494S.VC.cook_vector_circuit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:29:55.559815+00:00
-- url     : https://prove2.me/theorems/0a2e7706-7a2d-4139-a19f-ebfa257899b2
-- title:
--   Cook's register recursion for vector circuits of symmetric gates
-- statement:
--   Cook's register recursion evaluates layered vector circuits of single-exception symmetric gates. This is the vector (SIMD) form of the key step in the proof of Theorem 1.1 of the source.
--
--   Let $C$ be a well-formed vector circuit of depth $D$ (definition `CS494S_VCDefs`), let $\iota$ be its input assignment, let $\ell\le D$ be a level, and let $\rho$ be **any** assignment of integers to the registers. Write $A_\ell$ and $A_\ell^{-1}$ for the two directions of the recursion `cookA`. Then:
--
--   1. $A_\ell^{-1}(A_\ell(\rho))=\rho$, so the algorithm is reversible;
--   2. for every node $i$ and lane $s$ of level $\ell$,
--   $$A_\ell(\rho)\big(R[\ell,i,s]\big)=\rho\big(R[\ell,i,s]\big)+\big[\,(i,s)\text{ is a live lane and } \mathrm{val}_\iota(\ell,i,s)\,\big].$$
--
--   So $A_\ell$ adds the value of every node of level $\ell$ to its output register, whatever the initial register contents are. Running $A_D$ between two XOR passes of the low-order bits, followed by $A_D^{-1}$, therefore evaluates the circuit on a full memory and restores it.
-- source:
--   Morrison Orozco, Sheffield, Williams, Computing faster with a full memory, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/494.pdf, Section 3.1 (proof of Theorem 1.1, steps i-v), extended to SIMD vector nodes for Corollary 3.3

import Mathlib
import Definitions.hex_40.hex_d6.Def_CS494S_VCDefs

namespace CS494S.VC
theorem cook_vector_circuit (C : VC) (hC : C.WF) (iv : ℕ → ℕ → Bool) (ℓ : ℕ) (hℓ : ℓ ≤ C.depth)
    (ρ : Regs) :
    C.cookA iv ℓ true (C.cookA iv ℓ false ρ) = ρ ∧
    ∀ i s, C.cookA iv ℓ false ρ (.out ℓ i s) =
      ρ (.out ℓ i s) + (if C.Live ℓ i s && C.valAt iv ℓ i s then 1 else 0) := by sorry
end CS494S.VC

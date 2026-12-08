-- Prove2me | Theorems.hex_1d.hex_08.Thm_PPSLattice_PolyTimeOn_outputLength_le_pow_of_inputLength_le_pow
-- name    : PPSLattice.PolyTimeOn.outputLength_le_pow_of_inputLength_le_pow
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T20:53:50.091055+00:00
-- url     : https://prove2.me/theorems/1d084927-cbf1-5aa9-ba7c-79a389baba3e
-- title:
--   Uniform output-size exponent from an encoded input-size bound
-- statement:
--   Let one polynomial-time machine map each input code to its output. If every input code length is bounded by $B(a)^d$ for one exponent $d$ and input-dependent bases $B(a)\ge2$, then one exponent $c$ bounds every output length by $B(a)^c$.
-- source:
--   Reusable polynomial-size composition for the Figure 1 size-machine obligation. It combines the TM2 stack-growth bound at https://prove2.me/theorems/2fb8b590-f01a-4cad-8547-43da9b5402f2 with the output-length bound at https://prove2.me/theorems/ed2e4548-2f17-489d-bd7d-4b304b73c2e0.

import Definitions.hex_75.hex_f1.Def_PPSLattice_PolyTimeOn
open QAlgorithms.Complexity
set_option autoImplicit false

namespace PPSLattice

theorem PolyTimeOn.outputLength_le_pow_of_inputLength_le_pow {ι : Type}
    {code out : ι → Str} (h : PolyTimeOn code out) (base : ι → ℕ) (d : ℕ)
    (hbase : ∀ a, 2 ≤ base a)
    (hinput : ∀ a, (code a).length ≤ base a ^ d) :
    ∃ c : ℕ, ∀ a, (out a).length ≤ base a ^ c := by sorry

end PPSLattice

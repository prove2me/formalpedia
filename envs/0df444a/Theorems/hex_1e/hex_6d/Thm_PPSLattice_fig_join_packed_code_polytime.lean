-- Prove2me | Theorems.hex_1e.hex_6d.Thm_PPSLattice_fig_join_packed_code_polytime
-- name    : PPSLattice.fig_join_packed_code_polytime
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T21:28:02.76471+00:00
-- url     : https://prove2.me/theorems/1e6d2c7c-d355-5b66-9335-a7dd359cc76f
-- title:
--   The packed circuit-code transform for Figure 1 is polynomial-time computable
-- statement:
--   A deterministic TM2 machine computes the repaired Figure 1 circuit-code transform in time polynomial in its packed input length. It recovers the circuit input width from the hardwired data and the gates and outputs of both circuits, then emits the code of their repaired join. The machine must compute the total string function determined by the stated parser, including malformed inputs.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission, Figure 1 and Claim 4.11, pp. 22–23.

import Definitions.hex_f0.hex_64.Def_PPSLattice_FigJoinPacked
open QAlgorithms.Complexity
set_option autoImplicit false

namespace PPSLattice

theorem fig_join_packed_code_polytime : PolyTimeComputable figJoinPackedCode := by sorry

end PPSLattice

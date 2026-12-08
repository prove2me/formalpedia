-- Prove2me | Theorems.hex_44.hex_7b.Thm_PPSLattice_round2_uniform_bias
-- name    : PPSLattice.round2_uniform_bias
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T22:31:11.909026+00:00
-- url     : https://prove2.me/theorems/447b709e-e5e4-5a13-baab-a1fa1e3b88e1
-- title:
--   Rounding bias for a uniform residue
-- statement:
--   The probability that rounding a uniform residue gives one differs from one half by at most 1/(2q).
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission. Theorem 4.26, rounded-tag hybrid.

import Definitions.hex_07.hex_2f.Def_PPSLattice_round2

open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice

theorem round2_uniform_bias (q : ℕ) (hq : 0 < q) [NeZero q] [Nonempty (Fin q)] :
    |(((PMF.uniformOfFintype (Fin q)).map fun x =>
      round2 (q := q) (x.val : ZMod q)) true).toReal - 1/2| ≤ 1 / (2 * (q : ℝ)) := by sorry

end PPSLattice

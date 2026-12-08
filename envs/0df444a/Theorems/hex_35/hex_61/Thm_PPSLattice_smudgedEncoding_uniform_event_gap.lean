-- Prove2me | Theorems.hex_35.hex_61.Thm_PPSLattice_smudgedEncoding_uniform_event_gap
-- name    : PPSLattice.smudgedEncoding_uniform_event_gap
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T22:31:13.209942+00:00
-- url     : https://prove2.me/theorems/35613df6-aaaa-57f7-a4ca-adc59c96c5c6
-- title:
--   Statistical cost of encoding a uniform field element
-- statement:
--   Adding an independent uniform quotient coin to a uniform residue gives the integer encoding in Remark 4.9. Its acceptance probability for any Boolean test differs from uniform over the full bit range by at most 2 to the negative security parameter.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission. Remark 4.9 and Lemma 4.22.

import Mathlib
import Definitions.hex_af.hex_4c.Def_PPSLattice_uniformZq

open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice

theorem smudgedEncoding_uniform_event_gap (q lam : ℕ) (hq : 0 < q) (test : ℕ → Bool) :
    let width := Nat.clog 2 q + lam
    let k := 2^width/q
    let coded := (MinSumClust.unifOr (Finset.range k) (0 : ℕ)).bind
      fun r => (MinSumClust.unifOr (Finset.range q) (0 : ℕ)).map fun v => v + q*r
    |((coded.map test) true).toReal -
      (((MinSumClust.unifOr (Finset.range (2^width)) (0 : ℕ)).map test) true).toReal|
      ≤ ((2 : ℝ)^lam)⁻¹ := by sorry

end PPSLattice

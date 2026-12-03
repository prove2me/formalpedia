-- Prove2me | Theorems.hex_14.hex_30.Thm_CityHBS_lamport
-- name    : CityHBS.lamport
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-02T02:14:40.969482+00:00
-- url     : https://prove2.me/theorems/14302707-b15d-5f2e-8ed5-bbb02e83964f
-- title:
--   Lamport one-time signatures from one-way functions
-- statement:
--   For every $f:X\to Y$ and every one-time forger $A$ against Lamport's scheme on $\ell\ge1$ bits, $\mathrm{advLamport}(A)\le 2\ell\cdot\mathrm{advInv}(f,\mathrm{lamportRed}(f,A))$.
-- source:
--   Lamport, Constructing Digital Signatures from a One Way Function, SRI CSL-98, 1979

import Mathlib
import Definitions.hex_a2.hex_d7.Def_CityHBS

namespace CityHBS

/-- **Lamport 1979: one-time signatures from one-way functions.** For every function
`f : X → Y` and every one-time forger `A` against Lamport's scheme for `ℓ`-bit messages
(`ℓ ≥ 1`), the forging advantage is at most `2ℓ` times the inversion advantage of the fixed
reduction `lamportRed f A`. -/
theorem lamport {X Y : Type} [Fintype X] [Nonempty X] [DecidableEq Y] {ℓ : ℕ} [NeZero ℓ]
    (f : X → Y) (A : LForger X Y ℓ) :
    advLamport f A ≤ 2 * ℓ * advInv f (lamportRed f A) := by sorry

end CityHBS

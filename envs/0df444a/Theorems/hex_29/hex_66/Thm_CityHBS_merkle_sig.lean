-- Prove2me | Theorems.hex_29.hex_66.Thm_CityHBS_merkle_sig
-- name    : CityHBS.merkle_sig
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-02T02:14:41.380157+00:00
-- url     : https://prove2.me/theorems/2966ffd0-a984-5101-b416-ef475bf748e0
-- title:
--   Merkle signatures from one-time signatures
-- statement:
--   For every one-time signature scheme $S$, hashes $h$, $g$, depth $d$ and every adaptive forger $A$: $\mathrm{advMerkle}(A)\le 2^d\,\mathrm{advOTS}(\mathrm{otsRed}(A))+\mathrm{advCR}(\mathrm{crRed}(A))$.
-- source:
--   Merkle, A Certified Digital Signature, CRYPTO 1989, https://doi.org/10.1007/0-387-34805-0_21

import Mathlib
import Definitions.hex_a2.hex_d7.Def_CityHBS

namespace CityHBS

/-- **Merkle 1989: many-time signatures from one-time signatures.** For every one-time
signature scheme `S`, hash `h : Y → Y → Y`, leaf hash `g`, depth `d`, and every forger `A`
against the `2^d`-leaf Merkle scheme, the forging advantage is at most `2^d` times the
one-time advantage of the fixed reduction `otsRed h g A` plus the collision advantage of the
fixed reduction `crRed h g A`. -/
theorem merkle_sig (S : OTS) {Y : Type} [DecidableEq Y] (d : ℕ) (h : Y → Y → Y)
    (g : S.PK → Y) (A : MForger S (Y := Y) d) :
    advMerkle h g A ≤ 2 ^ d * advOTS S (otsRed h g A) + advCR h g A := by sorry

end CityHBS

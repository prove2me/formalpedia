-- Prove2me | Theorems.hex_09.hex_83.Thm_CityITPIR_single_server
-- name    : CityITPIR.single_server
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T04:00:06.069076+00:00
-- url     : https://prove2.me/theorems/0983e838-fbf5-5a2c-ab02-b4db0047620d
-- title:
--   Single-server IT-PIR needs $n$ bits
-- statement:
--   Let $n\ge 1$. Every perfectly correct, perfectly private one-round single-server PIR scheme for $n$-bit databases has at least $2^n$ possible answers; in particular its total communication is at least $n$ bits.
-- source:
--   CGKS, Private Information Retrieval, J. ACM 45(6) 1998, §1 (single-server lower bound)

import Definitions.hex_3c.hex_3b.Def_CityITPIR

namespace CityITPIR

/-- **CGKS95: single-server information-theoretic PIR is trivial.** Every perfectly correct,
perfectly private one-round single-server PIR scheme for `n`-bit databases (`n ≥ 1`) has at least `2^n`
possible answers, hence communicates at least `n` bits. -/
theorem single_server {n : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω] {Q A : Unit → Type}
    [∀ s, Fintype (Q s)] [∀ s, DecidableEq (Q s)] [∀ s, Fintype (A s)]
    (hn : 0 < n) (P : Scheme Unit (Fin n) Ω Q A) (hc : P.Correct) (hp : P.Private) :
    2 ^ n ≤ Fintype.card (A ()) ∧ n ≤ P.commBits := by sorry

end CityITPIR

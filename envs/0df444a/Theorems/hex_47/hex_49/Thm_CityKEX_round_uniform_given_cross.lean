-- Prove2me | Theorems.hex_47.hex_49.Thm_CityKEX_round_uniform_given_cross
-- name    : CityKEX.round_uniform_given_cross
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:38:10.954774+00:00
-- url     : https://prove2.me/theorems/474998c3-e393-5d14-a6fe-cafbe684624e
-- title:
--   Modular rounding is uniform given the cross-rounding (even modulus)
-- statement:
--   Let $q\ge1$ be even and $v$ uniform in $\mathbb{Z}_q$. With $\lfloor v\rceil_2=\lfloor\tfrac2q v\rceil\bmod 2$ (`rnd`) and $\langle v\rangle_2=\lfloor\tfrac4q v\rfloor\bmod 2$ (`cross`), both computed on the representative of $v$ in $[0,q)$, for all bits $b,h$ $$\Pr_v\bigl[\lfloor v\rceil_2=b\ \wedge\ \langle v\rangle_2=h\bigr]=\tfrac12\Pr_v\bigl[\langle v\rangle_2=h\bigr].$$ So the rounded bit is uniform conditioned on the hint.
-- source:
--   cf. C. Peikert, Lattice cryptography for the Internet, PQCrypto 2014, https://eprint.iacr.org/2014/070 — the claim that the modular rounding of a uniform element is uniform given its cross-rounding, for even modulus (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_dc.hex_53.Def_CityKEX

namespace CityKEX

open Matrix

/-- Rounding is uniform given the cross-rounding (cf. Peikert 2014): for even `q` and
uniform `v ∈ ℤ_q`, `Pr[⌊v⌉₂ = b ∧ ⟨v⟩₂ = h] = (1/2)·Pr[⟨v⟩₂ = h]` for all bits `b`, `h`. -/
theorem round_uniform_given_cross {q : ℕ} [NeZero q] (hq : Even q) (b h : Bool) :
    prob (fun v : ZMod q => rnd v = b ∧ cross v = h) =
      (1 / 2) * prob (fun v : ZMod q => cross v = h) := by sorry

end CityKEX

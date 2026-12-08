-- Prove2me | Theorems.hex_42.hex_e9.Thm_CityKEX_dbl_uniform
-- name    : CityKEX.dbl_uniform
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:38:10.976764+00:00
-- url     : https://prove2.me/theorems/42e9a43d-ffc6-5621-ae2e-9d61d0641f9a
-- title:
--   The randomised doubling of a uniform element of $\mathbb{Z}_q$ is uniform in $\mathbb{Z}_{2q}$
-- statement:
--   Let $q\ge1$. For $v\in\mathbb{Z}_q$ and two coin bits $c$, $\mathrm{dbl}(v,c)=2v-\bar e(c)\in\mathbb{Z}_{2q}$, where $\bar e$ is $0$ for two of the four coin values and $1$, $-1$ for one each. For every $z\in\mathbb{Z}_{2q}$, exactly two of the $4q$ pairs $(v,c)$ satisfy $\mathrm{dbl}(v,c)=z$. Hence $\mathrm{dbl}(v)$ is uniform when $v$ and the coins are.
-- source:
--   cf. C. Peikert, Lattice cryptography for the Internet, PQCrypto 2014, https://eprint.iacr.org/2014/070 — the randomised doubling function used for odd modulus (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_dc.hex_53.Def_CityKEX

namespace CityKEX

open Matrix

/-- The randomised doubling of a uniform element is uniform (cf. Peikert 2014): every
`z ∈ ℤ_{2q}` equals `dbl(v)` for exactly two of the `4q` pairs (`v ∈ ℤ_q`, coins). -/
theorem dbl_uniform {q : ℕ} [NeZero q] (z : ZMod (2 * q)) :
    (Finset.univ.filter (fun x : ZMod q × (Bool × Bool) => dbl x.1 x.2 = z)).card = 2 := by sorry

end CityKEX

-- Prove2me | Theorems.hex_2b.hex_36.Thm_CityElGamal_eg_cpa_converse
-- name    : CityElGamal.eg_cpa_converse
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:05:38.471866+00:00
-- url     : https://prove2.me/theorems/2b36ace8-15f8-5263-a672-bde4833f6ae8
-- title:
--   IND-CPA security of ElGamal ⇒ DDH (with equality)
-- statement:
--   For every DDH distinguisher $D$ (no assumption on $g$),
--   $$\mathrm{Adv}^{\mathrm{ddh}}_g(D) = \mathrm{Adv}^{\mathrm{cpa}}_{\mathrm{EG}}(\mathsf{ddhCPA}(D)),$$
--   where the fixed adversary $\mathsf{ddhCPA}(D)$ submits $m_0=1$, $m_1=g^s$ for uniform $s$, and on the challenge $(c_1,c_2)$ outputs $D(pk,c_1,c_2)$. With $b=0$ the triple $(g^x,g^r,g^{xr})$ is a DH triple; with $b=1$ it is $(g^x,g^r,g^{xr+s})$, a uniform triple.
-- source:
--   Y. Tsiounis and M. Yung, On the security of ElGamal based encryption, PKC 1998 (ElGamal is IND-CPA iff DDH holds), https://doi.org/10.1007/BFb0054019

import Mathlib
import Definitions.hex_9c.hex_9a.Def_CityElGamal

namespace CityElGamal

/-- IND-CPA security of ElGamal ⇒ DDH, with equality: every DDH distinguisher `D` has
exactly the IND-CPA advantage of the fixed adversary `ddhCPA g D` (messages `1` and a
uniform `g^s`). -/
theorem eg_cpa_converse {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (g : G)
    (D : DDHAdv G) :
    advDDH g D = advCPA (EG g) (ddhCPA g D) := by sorry

end CityElGamal

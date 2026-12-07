-- Prove2me | Theorems.hex_16.hex_88.Thm_CityElGamal_eg_cpa
-- name    : CityElGamal.eg_cpa
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:05:36.540711+00:00
-- url     : https://prove2.me/theorems/1688ac59-b6fb-5419-a00b-b2684fd1fc52
-- title:
--   DDH ⇒ IND-CPA security of ElGamal (tight, with equality)
-- statement:
--   Let $g$ generate $G$ (i.e. $\mathrm{ord}(g)=|G|$). For every two-stage IND-CPA adversary $A$ against ElGamal,
--   $$\mathrm{Adv}^{\mathrm{cpa}}_{\mathrm{EG}}(A) = 2\cdot \mathrm{Adv}^{\mathrm{ddh}}_g(\mathsf{egDDH}(A)),$$
--   where the fixed reduction $\mathsf{egDDH}(A)$ samples a bit $b$, on $(X,Y,Z)$ gives $A$ the public key $X$ and challenge $(Y, Z\cdot m_b)$, and outputs $1$ iff $A$ guesses $b$. (In the random-$Z$ world $Z m_b$ is uniform, so the reduction outputs $1$ with probability exactly $1/2$; this needs $g$ to be a generator.)
-- source:
--   Y. Tsiounis and M. Yung, On the security of ElGamal based encryption, PKC 1998 (ElGamal is IND-CPA iff DDH holds), https://doi.org/10.1007/BFb0054019; T. ElGamal, A public key cryptosystem and a signature scheme based on discrete logarithms, IEEE Trans. Inf. Theory 31(4), 1985, https://doi.org/10.1109/TIT.1985.1057074

import Mathlib
import Definitions.hex_9c.hex_9a.Def_CityElGamal

namespace CityElGamal

/-- DDH ⇒ IND-CPA security of ElGamal, with equality: if `g` generates `G`, every
IND-CPA adversary `A` has exactly twice the DDH advantage of the fixed reduction
`egDDH A`. -/
theorem eg_cpa {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (g : G)
    (hg : orderOf g = Fintype.card G) (A : CPAAdv G G (G × G)) :
    advCPA (EG g) A = 2 * advDDH g (egDDH A) := by sorry

end CityElGamal

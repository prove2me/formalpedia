-- Prove2me | Theorems.hex_3d.hex_93.Thm_CityRSA_amplify
-- name    : CityRSA.amplify
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:25:47.80159+00:00
-- url     : https://prove2.me/theorems/3d936d91-6473-552c-a662-94d06741952a
-- title:
--   Worst-case amplification of an RSA inverter
-- statement:
--   For every RSA key, every inverter $A$, every number of trials $t$, and every fixed unit $y$, the fixed reduction `ampRed t A` runs $t$ independent copies of `rsrRed A` on $y$ and outputs the first answer $z$ with $z^e=y$ (or $0$). Then
--   $$\Pr[\mathrm{ampRed}(t,A)(e,y)^e=y] = 1-\bigl(1-\mathrm{Adv}^{\mathrm{rsa}}(A)\bigr)^t.$$
-- source:
--   Standard

import Mathlib
import Definitions.hex_e0.hex_e9.Def_CityRSA

namespace CityRSA

/-- **Worst-case amplification.** For every key, inverter `A`, number of trials `t` and fixed
instance `y ∈ (ZMod n)ˣ`, the fixed reduction `ampRed t A` inverts `y` with probability
exactly `1 - (1 - Adv^rsa(A)) ^ t`. -/
theorem amplify (k : Key) (A : Inv k.n) (t : ℕ) (y : (ZMod k.n)ˣ) :
    succOn k (ampRed t A) y = 1 - (1 - advRSA k A) ^ t := by sorry

end CityRSA

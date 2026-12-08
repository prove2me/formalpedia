-- Prove2me | Theorems.hex_22.hex_bb.Thm_CityRegev_adv_le_sd
-- name    : CityRegev.adv_le_sd
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:12.853616+00:00
-- url     : https://prove2.me/theorems/22bb2b90-b583-5a5e-b433-986fb3c8ecf6
-- title:
--   Distinguishing advantage is at most the statistical distance
-- statement:
--   Let $X,Y$ be random variables with values in a finite set $Z$, each a function of uniform coins from a finite nonempty set, and let $D$ be a test with its own uniform coins $\gamma$ from a finite set. Then $$\bigl|\Pr[D(\gamma,X)=1]-\Pr[D(\gamma,Y)=1]\bigr|\le \mathrm{SD}(X,Y),\qquad \mathrm{SD}(X,Y)=\tfrac12\sum_{z\in Z}|\Pr[X=z]-\Pr[Y=z]|.$$
-- source:
--   Standard fact on statistical distance (folklore); used as in O. Regev, On lattices, learning with errors, random linear codes, and cryptography, STOC 2005 / J. ACM 2009, https://arxiv.org/abs/2401.03703 (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_39.hex_38.Def_CityRegev

namespace CityRegev

open Matrix

/-- A distinguisher's advantage is at most the statistical distance: for random variables
`X`, `Y` on `Z` and any (randomised) test `D`, `|Pr[D(X) = 1] - Pr[D(Y) = 1]| ≤ SD(X, Y)`. -/
theorem adv_le_sd {Ω₁ Ω₂ Γ Z : Type} [Fintype Ω₁] [Nonempty Ω₁] [Fintype Ω₂] [Nonempty Ω₂]
    [Fintype Γ] [Fintype Z] (X : Ω₁ → Z) (Y : Ω₂ → Z) (D : Γ → Z → Bool) :
    |prob (fun w : Γ × Ω₁ => D w.1 (X w.2) = true) -
        prob (fun w : Γ × Ω₂ => D w.1 (Y w.2) = true)| ≤ sd X Y := by sorry

end CityRegev

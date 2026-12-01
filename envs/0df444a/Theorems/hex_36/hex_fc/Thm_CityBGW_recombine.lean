-- Prove2me | Theorems.hex_36.hex_fc.Thm_CityBGW_recombine
-- name    : CityBGW.recombine
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:19:32.491215+00:00
-- url     : https://prove2.me/theorems/36fca0de-2164-5676-abc5-a228aa0ca97f
-- title:
--   Lagrange recombination recovers the secret
-- statement:
--   Let the points $\alpha_0,\dots,\alpha_{n-1}$ be distinct and $m<n$. For every $s\in F$ and $c\in F^m$,
--   $$\sum_{i<n}\lambda_i\Bigl(s+\sum_{j<m}c_j\alpha_i^{j+1}\Bigr)=s.$$

import Mathlib
import Definitions.hex_92.hex_de.Def_CityBGW

namespace CityBGW

theorem recombine {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n m : ℕ} (α : Fin n → F) (hα : Function.Injective α) (hm : m < n)
    (s : F) (c : Fin m → F) :
    recon α (share α s c) = s := by sorry

end CityBGW

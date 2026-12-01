-- Prove2me | Theorems.hex_2e.hex_27.Thm_Plinko_sampler_inverse
-- name    : Plinko.sampler_inverse
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T23:22:43.852496+00:00
-- url     : https://prove2.me/theorems/2e27f075-7a84-52d2-9277-18066b3fe309
-- title:
--   Exact inversion of the tree sampler
-- statement:
--   For every key $\kappa$ of the tree sampler from $[n]$ to $[m]$ ($m\ge1$) and every bin $y\in[m]$,
--   $$S^{-1}_\kappa(y)=\{x\in[n] : S_\kappa(x)=y\}.$$

import Definitions.hex_b2.hex_a6.Def_Plinko

namespace Plinko

/-- The tree sampler's inversion is exact for every key: `S⁻¹(κ, y) = {x | S(κ, x) = y}`. -/
theorem sampler_inverse {n m : ℕ} [NeZero m] (κ : Splits) (y : Fin m) :
    (sampleInv κ y : Finset (Fin n)) = Finset.univ.filter (fun x => sample κ x = y) := by
  sorry

end Plinko

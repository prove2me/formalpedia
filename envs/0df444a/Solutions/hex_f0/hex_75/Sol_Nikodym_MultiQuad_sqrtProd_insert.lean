-- Prove2me | solution 1 for Nikodym.MultiQuad.sqrtProd_insert
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:35:04.858395+00:00
-- url     : https://prove2.me/submissions/4c717916-2c93-427c-819e-b9e27433debf

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer

set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
namespace Nikodym.MultiQuad
theorem _root_.solution {p : ℕ} {T : Finset ℕ} (hp : p ∉ T) :
    sqrtProd (insert p T) = Real.sqrt p * sqrtProd T := by
  rw [sqrtProd, sqrtProd, prod_insert hp, Real.sqrt_mul (Nat.cast_nonneg _)]
end Nikodym.MultiQuad

-- Prove2me | Theorems.hex_29.hex_34.Thm_Scott1980_Neighborhood_D_X_interEq_computable
-- name    : Scott1980.Neighborhood.D_X_interEq_computable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:04.26077+00:00
-- url     : https://prove2.me/theorems/29343886-e114-5390-82e4-4d045fe18a43
-- title:
--   Neighborhood: D X inter Eq computable
-- statement:
--   **Theorem 8.8(c), Part 4 of 6, first half (`interEq_computable`, free).** `D_X c₁ ∩ D_X c₂ =
--   D_X c₃` is exactly `P.interEq_computable` reindexed along the primitive-recursive triple
--   `myFoldCode`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88k.lean#L92-L105
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88k.lean#L92-L105

import Definitions.hex_e2.hex_71.Def_Scott1980_Neighborhood_Theorem88j
import Definitions.hex_ad.hex_77.Def_Scott1980_Neighborhood_Theorem88k
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
variable {P qChar cons}
variable (P qChar cons)

theorem Scott1980.Neighborhood.D_X_interEq_computable (hqCharp : Nat.Primrec qChar) (hconsp : Nat.Primrec cons) :
    RecDecidable₃ (fun c₁ c₂ c₃ =>
      D_X P qChar cons c₁ ∩ D_X P qChar cons c₂ = D_X P qChar cons c₃) := by sorry

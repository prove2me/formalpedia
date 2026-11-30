-- Prove2me | solution 1 for Scott1980.Neighborhood.minLevel_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:14:11.985023+00:00
-- url     : https://prove2.me/submissions/628fcb90-37a4-4d24-b19f-849cca7472c0

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Theorems.hex_ec.hex_dc.Thm_Scott1980_Neighborhood_minLevel_eq
import Theorems.hex_89.hex_70.Thm_Scott1980_Neighborhood_minMask_eq

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution {k₁ m₁ k₂ m₂ : ℕ} (h : levelSet k₁ m₁ = levelSet k₂ m₂) :
    minLevel k₁ m₁ = minLevel k₂ m₂ ∧ minMask k₁ m₁ = minMask k₂ m₂ :=
  ⟨minLevel_eq h, minMask_eq h⟩
end Scott1980.Neighborhood

-- Prove2me | Theorems.hex_3d.hex_5c.Thm_WeilConjectures_Homological_iota_map_mapHomotopyCategoryPlusAdjunction_unit_app
-- name    : WeilConjectures.Homological.iota_map_mapHomotopyCategoryPlusAdjunction_unit_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:24.093499+00:00
-- url     : https://prove2.me/theorems/3d5c0662-b9d3-59dd-b4bd-551d85cb025a
-- title:
--   The unit on bounded below homotopy categories is the unit on homotopy categories
-- statement:
--   For an adjunction $F\dashv G$ of additive functors between preadditive categories, the unit of the induced adjunction on $K^+$ at $X$, viewed in $K$, is the unit of the induced adjunction on $K$ at $X$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8b.hex_a1.Def_WeilConjectures_Homological_MapHomologicalComplexUnit

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] {ι : Type*}
variable (adj : F ⊣ G)
  [(HomotopyCategory.quotient C (ComplexShape.up ℤ)).IsLocalization
    (HomologicalComplex.homotopyEquivalences C (ComplexShape.up ℤ))]
  [(HomotopyCategory.quotient D (ComplexShape.up ℤ)).IsLocalization
    (HomologicalComplex.homotopyEquivalences D (ComplexShape.up ℤ))]

theorem WeilConjectures.Homological.iota_map_mapHomotopyCategoryPlusAdjunction_unit_app (X : HomotopyCategory.Plus C) :
    (HomotopyCategory.Plus.ι C).map ((mapHomotopyCategoryPlusAdjunction adj).unit.app X) =
      (mapHomotopyCategoryAdjunction adj (ComplexShape.up ℤ)).unit.app
        ((HomotopyCategory.Plus.ι C).obj X) := by sorry

-- Prove2me | Theorems.hex_34.hex_b2.Thm_DirectedMap_Dihomotopy_covered_of_coveredPartwise
-- name    : DirectedMap.Dihomotopy.covered_of_coveredPartwise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:33:47.853333+00:00
-- url     : https://prove2.me/theorems/34b26ad6-d23a-536e-a416-436d37187206
-- title:
--   Dihomotopy: covered of covered Partwise
-- statement:
--   A dihomotopy that can be covered partwise by `1 × 1` squares is covered.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_cover.lean#L39-L52
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_cover.lean#L39-L52

import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover
set_option autoImplicit true
open Set DirectedMap
open scoped unitInterval
noncomputable section
open DirectedMap
open DirectedMap.Dihomotopy
variable {X : dTopCat} {f g : D(I, X)} {X₀ X₁ : Set X}

theorem DirectedMap.Dihomotopy.covered_of_coveredPartwise {F : Dihomotopy f g} {hX : X₀ ∪ X₁ = univ} (hF : coveredPartwise hX F 0 0) :
    covered F hX := by sorry

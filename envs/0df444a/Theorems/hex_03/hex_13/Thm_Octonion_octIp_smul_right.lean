-- Prove2me | Theorems.hex_03.hex_13.Thm_Octonion_octIp_smul_right
-- name    : Octonion.octIp_smul_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:13:08.073002+00:00
-- url     : https://prove2.me/theorems/0313c772-2f77-4bb3-9792-631554a04969
-- title:
--   Octonion: oct Ip smul right
-- statement:
--   The Octonion construction uses the oct Ip smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionModule.lean#L109-L111
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionModule.lean#L109-L111

import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Definitions.hex_bc.hex_59.Def_CompositionAlgebras_OctonionModule
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion

theorem Octonion.octIp_smul_right (r : ℝ) (x y : Octonion) :
    octIp x (r • y) = r * octIp x y := by sorry

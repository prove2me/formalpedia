-- Prove2me | Theorems.hex_26.hex_e3.Thm_Octonion_octIp_conj_cyc
-- name    : Octonion.octIp_conj_cyc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:36:01.15722+00:00
-- url     : https://prove2.me/theorems/26e3cffd-bb5f-5be2-b9ba-5a11ab980e44
-- title:
--   Octonion: oct Ip conj cyc
-- statement:
--   Cyclic rotation of a conjugated triple, in the `octIp` vocabulary the trace form on
--   hermitian octonionic matrices is written in.  This and `octIp_conj_cyc'` are the only
--   octonionic input that form's Euclidean hypothesis needs.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionModule.lean#L143-L146
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionModule.lean#L143-L146

import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Definitions.hex_bc.hex_59.Def_CompositionAlgebras_OctonionModule
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion

theorem Octonion.octIp_conj_cyc (a b c : Octonion) :
    octIp (mul (conj a) (conj b)) c = octIp (mul (conj b) (conj c)) a := by sorry

-- Prove2me | Theorems.hex_13.hex_ef.Thm_P2M_Octonion_octIp_conj_cyc__d83874f43ec4
-- name    : P2M_Octonion_octIp_conj_cyc__d83874f43ec4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:37:01.047294+00:00
-- url     : https://prove2.me/theorems/13effbbd-83f4-5a77-9596-151307d71da3
-- title:
--   P2 M Octonion oct Ip conj cyc  d83874f43ec4: P2 M Octonion oct Ip conj cyc  d83874f43ec4
-- statement:
--   Cyclic rotation the other way.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionModule.lean#L149-L151
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionModule.lean#L149-L151

import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Definitions.hex_bc.hex_59.Def_CompositionAlgebras_OctonionModule
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion

theorem P2M_Octonion_octIp_conj_cyc__d83874f43ec4 (a b c : Octonion) :
    octIp (mul (conj a) (conj b)) c = octIp (mul (conj c) (conj a)) b := by sorry

alias «Octonion».«octIp_conj_cyc'» := P2M_Octonion_octIp_conj_cyc__d83874f43ec4

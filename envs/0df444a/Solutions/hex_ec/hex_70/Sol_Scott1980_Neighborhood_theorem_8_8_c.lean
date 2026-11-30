-- Prove2me | solution 1 for Scott1980.Neighborhood.theorem_8_8_c
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:11:41.14314+00:00
-- url     : https://prove2.me/submissions/bd171471-aa29-495c-85ed-6577ffc6db30

import Definitions.hex_24.hex_64.Def_Scott1980_Neighborhood_Theorem88l
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_74.hex_44.Def_Scott1980_Neighborhood_Theorem88m
import Theorems.hex_92.hex_eb.Thm_Scott1980_Neighborhood_fixedNbhd_isEffectivelyGiven
import Theorems.hex_2d.hex_85.Thm_Scott1980_Neighborhood_fixedNbhd_subsystem


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
namespace Scott1980.Neighborhood
theorem _root_.solution {a : ApproximableMap U U} (_hfin : IsFinitaryProjection a)
    (hcomp : IsComputableMap UComputablePresentation UComputablePresentation a) :
    (fixedNbhd a).IsEffectivelyGiven ∧ fixedNbhd a ◁ U :=
  ⟨fixedNbhd_isEffectivelyGiven hcomp, fixedNbhd_subsystem a⟩
end Scott1980.Neighborhood

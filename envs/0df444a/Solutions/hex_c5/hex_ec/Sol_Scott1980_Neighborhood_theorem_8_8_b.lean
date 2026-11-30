-- Prove2me | solution 1 for Scott1980.Neighborhood.theorem_8_8_b
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:11:34.182407+00:00
-- url     : https://prove2.me/submissions/692839cc-2573-44e2-9c3e-e9964d7e80e8

import Definitions.hex_1d.hex_26.Def_Scott1980_Neighborhood_Theorem88f
import Definitions.hex_92.hex_96.Def_Scott1980_Neighborhood_Theorem88g
import Theorems.hex_81.hex_58.Thm_Domain_Recursive_REPred_proj
import Theorems.hex_b6.hex_4d.Thm_Scott1980_Neighborhood_DprimeUCode_inj_isComputableMap
import Theorems.hex_2c.hex_80.Thm_Scott1980_Neighborhood_DprimeUCode_proj_isComputableMap
import Theorems.hex_51.hex_1a.Thm_Scott1980_Neighborhood_isomorphic_DprimeUCode


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D) :
    ∃ (D' : NeighborhoodSystem ℚ) (P' : ComputablePresentation D') (h : D' ◁ U),
      (D ≅ᴰ D') ∧
        IsComputableMap P' UComputablePresentation h.inj ∧
        IsComputableMap UComputablePresentation P' h.proj :=
  ⟨DprimeUCode P, DprimeUCodePresentation P, DprimeUCode_subsystem P,
    isomorphic_DprimeUCode P, DprimeUCode_inj_isComputableMap P, DprimeUCode_proj_isComputableMap P⟩
end Scott1980.Neighborhood

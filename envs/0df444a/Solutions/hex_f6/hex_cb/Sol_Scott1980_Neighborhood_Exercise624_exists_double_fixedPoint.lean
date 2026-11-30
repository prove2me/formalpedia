-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise624.exists_double_fixedPoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:46:10.150527+00:00
-- url     : https://prove2.me/submissions/9145ada4-c33b-4e71-bdfc-80c995ce54cf

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_f6.hex_81.Def_Scott1980_Neighborhood_Exercise624
import Theorems.hex_62.hex_78.Thm_Scott1980_Neighborhood_Exercise624_fTok_GammaD_GammaE
import Theorems.hex_5f.hex_55.Thm_Scott1980_Neighborhood_Exercise624_gTok_GammaD_GammaE

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise624
namespace Scott1980.Neighborhood.Exercise624
theorem _root_.solution :
    ∃ Γd Γe : Set Str, ([] : Str) ∈ Γd ∧ ([] : Str) ∈ Γe ∧
      fTok Γd Γe = Γd ∧ gTok Γd Γe = Γe :=
  ⟨GammaD, GammaE, nil_mem_GammaD, nil_mem_GammaE, fTok_GammaD_GammaE, gTok_GammaD_GammaE⟩
end Scott1980.Neighborhood.Exercise624

-- Prove2me | solution 1 for Scott1980.Neighborhood.translateAbs_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T00:26:41.84765+00:00
-- url     : https://prove2.me/submissions/acb16a9f-ae12-4a67-aba3-5f1b00daacd2

import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}

theorem solution {a b body : ApproximableMap E E}
    (ha : IsRetraction a) (hb : IsRetraction b) :
    b.comp ((translateAbs a b body).comp a) = translateAbs a b body := by
  unfold translateAbs
  calc b.comp ((b.comp (body.comp a)).comp a)
      = b.comp (b.comp ((body.comp a).comp a)) := by rw [comp_assoc]
    _ = (b.comp b).comp ((body.comp a).comp a) := by rw [← comp_assoc]
    _ = b.comp (body.comp (a.comp a)) := by rw [hb, comp_assoc]
    _ = b.comp (body.comp a) := by rw [ha]

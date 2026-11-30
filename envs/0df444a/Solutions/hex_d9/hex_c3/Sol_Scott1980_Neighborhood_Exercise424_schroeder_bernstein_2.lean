-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise424.schroeder_bernstein
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:34:34.679133+00:00
-- url     : https://prove2.me/submissions/b8d9a35d-1119-4187-a236-ec3793b3770c

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Tactic
import Definitions.hex_df.hex_87.Def_Scott1980_Neighborhood_Exercise424

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise424
open Scott1980.Neighborhood.Exercise414 Function
variable {A B : Type*} {f : A → B} {g : B → A}
namespace Scott1980.Neighborhood.Exercise424
theorem _root_.solution (hf : Injective f) (hg : Injective g) :
    ∃ h : A → B, Bijective h :=
  ⟨sbFun f g, sbFun_injective hf, sbFun_surjective hg⟩
end Scott1980.Neighborhood.Exercise424

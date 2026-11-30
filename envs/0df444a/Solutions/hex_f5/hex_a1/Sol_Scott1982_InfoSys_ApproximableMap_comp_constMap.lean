-- Prove2me | solution 1 for Scott1982.InfoSys.ApproximableMap.comp_constMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:26:17.975605+00:00
-- url     : https://prove2.me/submissions/a4044095-2c4b-43c5-9622-049639d0a647

import Definitions.hex_ca.hex_47.Def_Scott1982_Proposition53
import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Definitions.hex_c2.hex_61.Def_Scott1982_Proposition56
import Theorems.hex_ab.hex_88.Thm_Scott1982_InfoSys_ApproximableMap_constMap_toElement
import Theorems.hex_c8.hex_c9.Thm_Scott1982_InfoSys_ApproximableMap_comp_toElement
import Theorems.hex_3c.hex_97.Thm_Scott1982_InfoSys_ApproximableMap_ext_iff_toElement


set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
open Scott1982.InfoSys.ApproximableMap
variable {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
variable {A : InfoSys α} {B : InfoSys β} {C : InfoSys γ} {D : InfoSys δ}
namespace Scott1982.InfoSys.ApproximableMap
theorem _root_.solution (f : ApproximableMap B C) (b : B.Element) :
    comp f (constMap (A := A) b) = constMap (A := A) (f.toElement b) :=
  (ext_iff_toElement _ _).2 fun x => by
    rw [comp_toElement, constMap_toElement, constMap_toElement]
end Scott1982.InfoSys.ApproximableMap

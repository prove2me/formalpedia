-- Prove2me | solution 1 for Psi.area_base_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T23:35:42.472063+00:00
-- url     : https://prove2.me/submissions/e891f993-c85b-4e83-a963-e714155282a3

import Definitions.hex_14.hex_35.Def_RequestProject_Psi_PhiBasic
import Definitions.hex_e9.hex_bf.Def_RequestProject_Psi_Area
import Theorems.hex_71.hex_ea.Thm_Psi_areaH_append
import Theorems.hex_4d.hex_38.Thm_Psi_area_eq_areaH
import Theorems.hex_24.hex_c3.Thm_Psi_areaH_replicate_false
import Theorems.hex_b2.hex_08.Thm_Psi_areaH_replicate_true
import Theorems.hex_da.hex_73.Thm_Psi_areaH_fUD0
import Theorems.hex_2d.hex_73.Thm_Psi_isDyckAux_iff
import Theorems.hex_0d.hex_26.Thm_Psi_isDyck_base
import Theorems.hex_0f.hex_f6.Thm_Psi_runHeight_flatten_UD


set_option autoImplicit true
open Psi
namespace Psi
theorem _root_.solution (l k : ℕ) :
    area ((List.replicate l [true, false]).flatten ++ List.replicate (k + 1) true
      ++ List.replicate (k + 1) false) = 0 := by
  have hd : validFrom ((List.replicate l [true, false]).flatten ++ List.replicate (k + 1) true
      ++ List.replicate (k + 1) false) 0 := ((isDyckAux_iff _ 0).mp (isDyck_base l k)).1
  have hAeq : areaH ((List.replicate l [true, false]).flatten) 0 false = 0 := areaH_fUD0 l false
  have hAht : runHeight ((List.replicate l [true, false]).flatten) 0 = 0 := runHeight_flatten_UD l 0
  have key : (area ((List.replicate l [true, false]).flatten ++ List.replicate (k + 1) true
      ++ List.replicate (k + 1) false) : Int) = 0 := by
    rw [area_eq_areaH _ hd, areaH_append, areaH_append, hAeq, hAht,
      areaH_replicate_true, areaH_replicate_false]
    simp
  exact_mod_cast key
end Psi

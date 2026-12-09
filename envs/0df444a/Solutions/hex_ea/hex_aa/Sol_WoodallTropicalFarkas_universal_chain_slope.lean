-- Prove2me | solution 1 for WoodallTropicalFarkas.universal_chain_slope
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:54:33.715532+00:00
-- url     : https://prove2.me/submissions/ee2ed600-12e3-411f-8727-3f9ea0119033

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ
import Theorems.hex_dc.hex_d6.Thm_WoodallTropicalFarkas_sumChainMinAux_closed

open WoodallTropicalFarkas

theorem solution (tau : Nat) (htau : tau >= 2) :
    2 * (((tau : Int) - 1) + sumChainMinAux (tau : Int) (tau - 1)) =
    -(((tau : Int) - 1) * ((tau : Int) - 2)) := by
  rw [Int.mul_add, sumChainMinAux_closed]
  have hcast : ((tau - 1 : Nat) : Int) = (tau : Int) - 1 := by omega
  rw [hcast]
  have ha : ((tau : Int) - 1) + 1 - 2 * (tau : Int) = -(tau : Int) := by omega
  rw [ha, Int.mul_neg]
  have hsub : ((tau : Int) - 1) * ((tau : Int) - 2) =
              ((tau : Int) - 1) * (tau : Int) - ((tau : Int) - 1) * 2 := by
    rw [Int.mul_sub]
  have hcomm : ((tau : Int) - 1) * 2 = 2 * ((tau : Int) - 1) := Int.mul_comm _ _
  omega

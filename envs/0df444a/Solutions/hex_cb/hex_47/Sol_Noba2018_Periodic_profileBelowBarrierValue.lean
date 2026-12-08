-- Prove2me | solution 1 for Noba2018.Periodic.profileBelowBarrierValue
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:41:04.347344+00:00
-- url     : https://prove2.me/submissions/6b7bc48b-ef54-4b3f-b749-682adae076e0

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_5c.hex_74.Thm_Noba2018_Periodic_wbarNonpositive

open Noba2018.Periodic
noncomputable section
set_option autoImplicit false

theorem solution (W V : ℝ → ℝ) (r C b x : ℝ)
    (hV0 : ∀ t < 0, V t = 0) (hx : x ≤ b) :
    r*(W x+r*Noba2018.Periodic.convolution W V b x-r*W b*Wbar V (x-b))/C-
      r*Wdouble V (x-b) = r*W x/C := by
  have hB (y : ℝ) (hy : y ≤ 0) : Wbar V y = 0 := wbarNonpositive V hV0 y hy
  have hBB : Wdouble V (x-b) = 0 := wbarNonpositive (Wbar V)
    (fun y hy => hB y hy.le) (x-b) (sub_nonpos.mpr hx)
  rw [Noba2018.Periodic.convolution,if_pos hx,hB _ (sub_nonpos.mpr hx),hBB]
  simp

#print axioms solution

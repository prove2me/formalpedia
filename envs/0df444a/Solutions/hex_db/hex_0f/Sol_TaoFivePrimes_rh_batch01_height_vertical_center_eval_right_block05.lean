-- Prove2me | solution 1 for TaoFivePrimes.rh_batch01_height_vertical_center_eval_right_block05
-- status  : ACCEPTED   (prove)
-- author  : @raresbuhai
-- created : 2026-10-16T09:55:23.400999+00:00
-- url     : https://prove2.me/submissions/209f7681-9e46-4d1c-ba2e-5004f66f9119

import Mathlib
import Definitions.hex_79.hex_d1.Def_TaoFivePrimes_RHBatch01VerticalCenterValuesRight
import Definitions.hex_03.hex_ad.Def_TaoFivePrimes_RHBatch01VerticalJetsRight
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
theorem solution :
 ((List.range 16).map (fun i=>(List.range 8).map (fun k=>
  let p:=RHBatch01VerticalCenter.evaluate RHBatch01VerticalCenterValuesRight.values (80+i) k
  (p.1/(2:Int)^48,p.2/(2:Int)^48))))=
 ((List.range 16).map (fun i=>(List.range 8).map (fun k=>
  RHBatch01ContourCoefficientData.decode (((((RHBatch01VerticalJetsRight.rows)[(8*(80+i)+k)/512]?).getD [])[((8*(80+i)+k)%512)]?).getD 0)))) := by decide +kernel
#print axioms solution

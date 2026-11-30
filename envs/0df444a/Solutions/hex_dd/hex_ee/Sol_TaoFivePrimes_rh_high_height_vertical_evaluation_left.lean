-- Prove2me | solution 1 for TaoFivePrimes.rh_high_height_vertical_evaluation_left
-- status  : ACCEPTED   (prove)
-- author  : @raresbuhai
-- created : 2026-10-15T11:42:41.847538+00:00
-- url     : https://prove2.me/submissions/4954f6ff-9649-4fbd-92d9-a27087b6d7ce

import Mathlib
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_bd.hex_fc.Def_TaoFivePrimes_RHHighVerticalCenterValuesLeft
import Definitions.hex_41.hex_0e.Def_TaoFivePrimes_RHHighVerticalJetsLeft
import Theorems.hex_05.hex_0c.Thm_TaoFivePrimes_rh_high_height_vertical_center_eval_left_block00
import Theorems.hex_4c.hex_cf.Thm_TaoFivePrimes_rh_high_height_vertical_center_eval_left_block01
import Theorems.hex_4f.hex_28.Thm_TaoFivePrimes_rh_high_height_vertical_center_eval_left_block02
import Theorems.hex_e8.hex_25.Thm_TaoFivePrimes_rh_high_height_vertical_center_eval_left_block03
import Theorems.hex_a6.hex_91.Thm_TaoFivePrimes_rh_high_height_vertical_center_eval_left_block04
import Theorems.hex_2a.hex_e1.Thm_TaoFivePrimes_rh_high_height_vertical_center_eval_left_block05
import Theorems.hex_74.hex_c8.Thm_TaoFivePrimes_rh_high_height_vertical_center_eval_left_block06
import Theorems.hex_c1.hex_9f.Thm_TaoFivePrimes_rh_high_height_vertical_center_eval_left_block07
import Theorems.hex_9e.hex_46.Thm_TaoFivePrimes_rh_high_height_vertical_center_eval_left_block08
namespace RHHighVerticalEvaluationLeft
lemma map_at {α : Type} (f : Nat→α) (d : α) (N i : Nat) (hi:i<N) :
 (((List.range N).map f)[i]?).getD d=f i := by
 rw[List.getElem?_eq_getElem (by simp only[List.length_map,List.length_range];exact hi),Option.getD_some,
  List.getElem_map,List.getElem_range]
end RHHighVerticalEvaluationLeft
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem solution (j k : Nat) (hj:j≤128) (hk:k<8) :
 let p:=RHHighVerticalCenter.evaluate RHHighVerticalCenterValuesLeft.values j k
 (p.1/(2:Int)^48,p.2/(2:Int)^48)=RHHighContourVector.decode
  (((((RHHighVerticalJetsLeft.rows)[(8*j+k)/512]?).getD [])[((8*j+k)%512)]?).getD 0) := by
 let b:=j/16
 let i:=j%16
 have hb:b<9:=by dsimp[b];omega
 have he:16*b+i=j:=by dsimp[b,i];omega
 interval_cases b
 · have hi:i<16:=by dsimp[i] at *;omega
   have h:=TaoFivePrimes.rh_high_height_vertical_center_eval_left_block00
   have hh:=congrArg (fun xs:List (List (Int×Int))=>(((xs[i]?).getD [])[k]?).getD (0,0)) h
   simp only[RHHighVerticalEvaluationLeft.map_at _ _ 16 i hi,RHHighVerticalEvaluationLeft.map_at _ _ 8 k hk] at hh
   have he':0+i=j:=by omega
   rw[he'] at hh
   exact hh
 · have hi:i<16:=by dsimp[i] at *;omega
   have h:=TaoFivePrimes.rh_high_height_vertical_center_eval_left_block01
   have hh:=congrArg (fun xs:List (List (Int×Int))=>(((xs[i]?).getD [])[k]?).getD (0,0)) h
   simp only[RHHighVerticalEvaluationLeft.map_at _ _ 16 i hi,RHHighVerticalEvaluationLeft.map_at _ _ 8 k hk] at hh
   have he':16+i=j:=by omega
   rw[he'] at hh
   exact hh
 · have hi:i<16:=by dsimp[i] at *;omega
   have h:=TaoFivePrimes.rh_high_height_vertical_center_eval_left_block02
   have hh:=congrArg (fun xs:List (List (Int×Int))=>(((xs[i]?).getD [])[k]?).getD (0,0)) h
   simp only[RHHighVerticalEvaluationLeft.map_at _ _ 16 i hi,RHHighVerticalEvaluationLeft.map_at _ _ 8 k hk] at hh
   have he':32+i=j:=by omega
   rw[he'] at hh
   exact hh
 · have hi:i<16:=by dsimp[i] at *;omega
   have h:=TaoFivePrimes.rh_high_height_vertical_center_eval_left_block03
   have hh:=congrArg (fun xs:List (List (Int×Int))=>(((xs[i]?).getD [])[k]?).getD (0,0)) h
   simp only[RHHighVerticalEvaluationLeft.map_at _ _ 16 i hi,RHHighVerticalEvaluationLeft.map_at _ _ 8 k hk] at hh
   have he':48+i=j:=by omega
   rw[he'] at hh
   exact hh
 · have hi:i<16:=by dsimp[i] at *;omega
   have h:=TaoFivePrimes.rh_high_height_vertical_center_eval_left_block04
   have hh:=congrArg (fun xs:List (List (Int×Int))=>(((xs[i]?).getD [])[k]?).getD (0,0)) h
   simp only[RHHighVerticalEvaluationLeft.map_at _ _ 16 i hi,RHHighVerticalEvaluationLeft.map_at _ _ 8 k hk] at hh
   have he':64+i=j:=by omega
   rw[he'] at hh
   exact hh
 · have hi:i<16:=by dsimp[i] at *;omega
   have h:=TaoFivePrimes.rh_high_height_vertical_center_eval_left_block05
   have hh:=congrArg (fun xs:List (List (Int×Int))=>(((xs[i]?).getD [])[k]?).getD (0,0)) h
   simp only[RHHighVerticalEvaluationLeft.map_at _ _ 16 i hi,RHHighVerticalEvaluationLeft.map_at _ _ 8 k hk] at hh
   have he':80+i=j:=by omega
   rw[he'] at hh
   exact hh
 · have hi:i<16:=by dsimp[i] at *;omega
   have h:=TaoFivePrimes.rh_high_height_vertical_center_eval_left_block06
   have hh:=congrArg (fun xs:List (List (Int×Int))=>(((xs[i]?).getD [])[k]?).getD (0,0)) h
   simp only[RHHighVerticalEvaluationLeft.map_at _ _ 16 i hi,RHHighVerticalEvaluationLeft.map_at _ _ 8 k hk] at hh
   have he':96+i=j:=by omega
   rw[he'] at hh
   exact hh
 · have hi:i<16:=by dsimp[i] at *;omega
   have h:=TaoFivePrimes.rh_high_height_vertical_center_eval_left_block07
   have hh:=congrArg (fun xs:List (List (Int×Int))=>(((xs[i]?).getD [])[k]?).getD (0,0)) h
   simp only[RHHighVerticalEvaluationLeft.map_at _ _ 16 i hi,RHHighVerticalEvaluationLeft.map_at _ _ 8 k hk] at hh
   have he':112+i=j:=by omega
   rw[he'] at hh
   exact hh
 · have hi:i<1:=by dsimp[i] at *;omega
   have h:=TaoFivePrimes.rh_high_height_vertical_center_eval_left_block08
   have hh:=congrArg (fun xs:List (List (Int×Int))=>(((xs[i]?).getD [])[k]?).getD (0,0)) h
   simp only[RHHighVerticalEvaluationLeft.map_at _ _ 1 i hi,RHHighVerticalEvaluationLeft.map_at _ _ 8 k hk] at hh
   have he':128+i=j:=by omega
   rw[he'] at hh
   exact hh

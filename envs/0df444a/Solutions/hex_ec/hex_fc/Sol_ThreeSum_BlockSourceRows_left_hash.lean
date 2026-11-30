-- Prove2me | solution 1 for ThreeSum.BlockSourceRows.left_hash
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:24:17.393058+00:00
-- url     : https://prove2.me/submissions/a9b7ef81-2aac-4907-a010-e1aafb2a9a95

import Definitions.hex_12.hex_f5.Def_Submission_ThreeSum_LightSourceRowScan
import Definitions.hex_05.hex_09.Def_Submission_ThreeSum_BlockCoefficientRows
import Definitions.hex_74.hex_12.Def_Submission_ThreeSum_BlockSourceRows
import Theorems.hex_8b.hex_9a.Thm_ThreeSum_BlockSourceRows_bits_fin
import Theorems.hex_e4.hex_bc.Thm_ThreeSum_BlockSourceRows_hash_eq_eval
import Theorems.hex_5f.hex_5a.Thm_ThreeSum_OneHotMask_eval_rawLeft


set_option autoImplicit false
open ThreeSum ThreeSum.BlockSourceRows
open Finset BlockRows BlockIndex LightSourceRowScan
open LocalHashMoments
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace ThreeSum.BlockSourceRows
theorem _root_.solution {h J : ℕ} (S : Finset (Coord J (512*h))) (j : Fin J)
    (w : Weight (512*h) (LocalField h)) :
    (hash (bits S j) (OneHotMask.extend fun i => (w (i,false)).val)
      (OneHotMask.extend fun i => (w (i,true)).val) (512*h) : ℤ) =
      GlobalEncoding.rawHash w (LocalGraph.leftWord (row S j)) := by
  rw [hash_eq_eval (row S j) (bits S j) _ _ (bits_fin S j),OneHotMask.eval_rawLeft]
end ThreeSum.BlockSourceRows

-- Prove2me | solution 3 for ThreeSum.SourceBandPartition.equiv_value
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:35:01.91954+00:00
-- url     : https://prove2.me/submissions/29d16a42-239b-49c9-9d44-ad6179ad80ce

import Definitions.hex_62.hex_0d.Def_Submission_ThreeSum_SourceBandLayout
import Definitions.hex_5b.hex_47.Def_Submission_ThreeSum_SourceBandPartition
set_option autoImplicit false
open ThreeSum ThreeSum.SourceBandPartition
open BandPartition SourceBandLayout
theorem solution {n g i : ℕ} (f : ℕ → ℤ) (j : Fin (len n g i)) :
    f (start g i+j.val) = f ((equiv n g i j).val.val) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold start; try unfold j.val; try unfold equiv; first | rfl | omega | ring | norm_num | simp_all | grind)

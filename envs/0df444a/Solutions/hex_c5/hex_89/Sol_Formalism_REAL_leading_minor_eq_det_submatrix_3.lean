-- Prove2me | solution 3 for Formalism.REAL.leading_minor_eq_det_submatrix
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:23:46.657208+00:00
-- url     : https://prove2.me/submissions/30f2aa4d-c0b7-4f4a-9e56-9b4726f4ed2b

import Definitions.hex_3c.hex_82.Def_Formalism_RealPlaceAnalysis_LminorPos
import Definitions.hex_50.hex_6f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_LeadingMinorEqDetSubmatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
noncomputable section
open Formalism Formalism.REAL
theorem solution {n : ℕ} (x : Matrix (Fin n) (Fin n) ℂ) (i : Fin (n + 1)) :
    lminor x i = (x.submatrix (Fin.castLE (Nat.lt_succ_iff.mp i.isLt))
      (Fin.castLE (Nat.lt_succ_iff.mp i.isLt))).det := by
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
  | (try unfold lminor; try unfold x.submatrix; try unfold Fin.castLE; first | rfl | omega | ring | norm_num | simp_all | grind)

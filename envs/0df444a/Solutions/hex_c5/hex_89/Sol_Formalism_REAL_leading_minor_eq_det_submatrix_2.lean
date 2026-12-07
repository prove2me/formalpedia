-- Prove2me | solution 2 for Formalism.REAL.leading_minor_eq_det_submatrix
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:31:44.244799+00:00
-- url     : https://prove2.me/submissions/cd4179ea-bc7d-497f-badf-1a4c9705ae61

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

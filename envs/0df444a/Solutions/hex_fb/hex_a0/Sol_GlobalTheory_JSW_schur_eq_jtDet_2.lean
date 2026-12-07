-- Prove2me | solution 2 for GlobalTheory.JSW.schur_eq_jtDet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:15:09.520017+00:00
-- url     : https://prove2.me/submissions/fa3d9d7a-29c2-4809-9fa6-8c3d06c211e1

import Mathlib
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurEqJtDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JSW
theorem solution (n : ℕ) (l : Fin n → ℕ) :
    schur n l = jtDet n (fun k => MvPolynomial.hsymm (Fin n) ℤ k) l := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

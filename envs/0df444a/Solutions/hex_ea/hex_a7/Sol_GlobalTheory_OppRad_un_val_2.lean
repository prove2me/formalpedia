-- Prove2me | solution 2 for GlobalTheory.OppRad.un_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:51:20.138081+00:00
-- url     : https://prove2.me/submissions/58ddffd9-5a1c-4637-9451-153989394c93

import Mathlib
import Definitions.hex_95.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OppRad
open scoped Classical
variable {R : Type} [Ring R]
theorem solution (x : R) (h : x * x = 0) : (un x h).val = 1 + x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold val; first | rfl | simp_all | ring | omega | grind | aesop)

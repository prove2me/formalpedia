-- Prove2me | solution 3 for GlobalTheory.SchurExt.SmoothPart.map_Dof
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:11:41.147182+00:00
-- url     : https://prove2.me/submissions/c4ce2380-82b7-4a64-b5ba-715b270290df

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_bc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContDiffOnChartSchurComplementExtension
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurExt GlobalTheory.SchurExt.SmoothPart
variable {R S : Type} [CommRing R] [CommRing S] (p : R →+* S) {m r : ℕ}
theorem solution (M : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) R) :
    (Dof M).map p = Dof (M.map p) := by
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
  | (try unfold Dof; try unfold map; try unfold M.map; first | rfl | omega | ring | norm_num | simp_all | grind)

-- Prove2me | solution 3 for GlobalTheory.DetEqv.BlockForm.blockIndex_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:43:37.633622+00:00
-- url     : https://prove2.me/submissions/ef17b65e-61d9-4af8-961a-53bfff6fea0f

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_28.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.BlockForm
theorem solution (x m : ℕ) (j : Fin m) : GlobalTheory.ThK.MidJac.e2 x m ⟨1, j⟩ = Fin.natAdd x j := by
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
  | (try unfold GlobalTheory.ThK.MidJac.e2; try unfold Fin.natAdd; first | rfl | simp_all | ring | omega | grind | aesop)

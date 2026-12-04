-- Prove2me | solution 1 for CrystallineSemistableComparison.D.grF_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:37:20.282023+00:00
-- url     : https://prove2.me/submissions/1553a502-ffb5-4096-b6ce-6b4a1c729b33

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_1f.hex_2b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SmulMemFiltrationGraded
import Theorems.hex_55.hex_91.Thm_P2M_CrystallineSemistableComparison_D_dxi_mem_fil__3f94902634cc
import Theorems.hex_7e.hex_fc.Thm_CrystallineSemistableComparison_D_grF_apply
import Theorems.hex_bf.hex_4c.Thm_CrystallineSemistableComparison_D_fv_mkF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TensorProduct GroundTheory.PAdicHodge CrystallineSemistableComparison.CH
open CrystallineSemistableComparison CrystallineSemistableComparison.D
open PAlg
variable {l : ℕ} [Fact l.Prime]
namespace CrystallineSemistableComparison.D
theorem _root_.solution (h : RGr l) (A : PAlg l) (n r : ℕ) : Function.Surjective (grF h A n r) := by
  intro u
  obtain ⟨u', rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(l : A.U) ^ n}) u
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {A.xi}) u'
  refine ⟨mkF (A.toAcr n x * A.dxi n r) (Ideal.mul_mem_left _ _ (dxi_mem_fil' A n r)), ?_⟩
  exact grF_apply h A _ x (by rw [fv_mkF, sub_self]; exact zero_mem _)
end CrystallineSemistableComparison.D

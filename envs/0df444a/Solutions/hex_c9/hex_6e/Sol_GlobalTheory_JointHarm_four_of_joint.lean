-- Prove2me | solution 1 for GlobalTheory.JointHarm.four_of_joint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:05:43.1125+00:00
-- url     : https://prove2.me/submissions/d735e203-b093-41fa-8e80-5d99dfb71ec8

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
import Definitions.hex_87.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnDegrees
import Definitions.hex_72.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivationProdPow
import Definitions.hex_fd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulMinorPoly
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowColWeightsAgree
import Definitions.hex_20.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FnShapeOfJointShape
import Definitions.hex_13.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LengthAddLeOfDisjoint
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsSubOfDisjoint
import Theorems.hex_1a.hex_c0.Thm_GlobalTheory_JointHarm_exists_sep
import Theorems.hex_95.hex_ef.Thm_GlobalTheory_JointHarm_IsSide_exists_sep
import Theorems.hex_fd.hex_c3.Thm_GlobalTheory_JointHarm_blockHW_rv_iff
import Theorems.hex_81.hex_d6.Thm_GlobalTheory_JointHarm_weights_rv
import Theorems.hex_49.hex_90.Thm_GlobalTheory_JointHarm_BlockWeights_row_col_weights_agree
import Theorems.hex_37.hex_c4.Thm_GlobalTheory_JointHarm_isSide_one
import Theorems.hex_5f.hex_12.Thm_GlobalTheory_JointHarm_isSide_two
import Theorems.hex_8f.hex_ba.Thm_GlobalTheory_JointHarm_zA_inj
import Theorems.hex_6e.hex_25.Thm_GlobalTheory_JointHarm_zB_inj
import Theorems.hex_e3.hex_3d.Thm_GlobalTheory_JointHarm_zC_inj
import Theorems.hex_41.hex_0b.Thm_GlobalTheory_JointHarm_zD_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
variable {p q r s : ℕ}
namespace GlobalTheory.JointHarm
theorem _root_.solution {μ : Ix p q → ℚ} {μ' : Ix r s → ℚ} {P : Pol p q r s} (hP : P ≠ 0)
    (h : P ∈ jointHW μ μ') : ∃ α β γ δ, ShapeData μ μ' α β γ δ ∧ FourHW α β γ δ P := by
  have hid : Function.Injective (id : Ln p q r s → Ln p q r s) := Function.injective_id
  obtain ⟨⟨A, B, -, -, hAB, eAB, sAB⟩, C, D, -, -, hCD, eCD, sCD⟩ :=
    isSide_one.exists_sep hid hP h.1.1 h.2.2
  obtain ⟨⟨A', D', mA, mD, hAD, eAD, sAD⟩, C', B', mC, mB, hCB, eCB, sCB⟩ :=
    isSide_two.exists_sep Prod.swap_injective hP h.1.2 h.2.1
  obtain ⟨α, a1, a2, a3, a4⟩ := BlockWeights.row_col_weights_agree _ r p (bA p q r s) (zA_inj hid)
    P A' A hP mA sAD.2.2.1 sAB.2.2.1 sAD.1 sAB.1
  obtain ⟨γ, c1, c2, c3, c4⟩ := BlockWeights.row_col_weights_agree _ s q (bC p q r s) (zC_inj hid)
    P C' C hP mC sCB.2.2.1 sCD.2.2.1 sCB.1 sCD.1
  obtain ⟨β, b1, b2, b3, b4⟩ := weights_rv (z := bB p q r s) (zB_inj hid) hP mB sCB.2.2.2 sAB.2.2.2
    sCB.2.1 sAB.2.1
  obtain ⟨δ, d1, d2, d3, d4⟩ := weights_rv (z := bD p q r s) (zD_inj hid) hP mD sAD.2.2.2 sCD.2.2.2
    sAD.2.1 sCD.2.1
  rw [min_comm] at a2 b2 c2 d2
  refine ⟨α, β, γ, δ, ⟨a1, b1, c1, d1, a2, b2, c2, d2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨sAD.2.2.1, sAB.2.2.1, fun i => a3 i ▸ sAD.1 i, fun i => a4 i ▸ sAB.1 i⟩,
    (blockHW_rv_iff _ _ _).2
      ⟨sCB.2.2.2, sAB.2.2.2, fun i => b3 i ▸ sCB.2.1 i, fun i => b4 i ▸ sAB.2.1 i⟩,
    ⟨sCB.2.2.1, sCD.2.2.1, fun i => c3 i ▸ sCB.1 i, fun i => c4 i ▸ sCD.1 i⟩,
    (blockHW_rv_iff _ _ _).2
      ⟨sAD.2.2.2, sCD.2.2.2, fun i => d3 i ▸ sAD.2.1 i, fun i => d4 i ▸ sCD.2.1 i⟩⟩ <;> intro i
  · rw [← a4, ← b4]; exact hAB i
  · rw [← c4, ← d4]; exact hCD i
  · rw [← a3, ← d3]; exact hAD i
  · rw [← c3, ← b3]; exact hCB i
  · rw [← a4, ← b4]; exact eAB i
  · rw [← c4, ← d4]; exact eCD i
  · rw [← a3, ← d3]; exact eAD i
  · rw [← c3, ← b3]; exact eCB i
end GlobalTheory.JointHarm

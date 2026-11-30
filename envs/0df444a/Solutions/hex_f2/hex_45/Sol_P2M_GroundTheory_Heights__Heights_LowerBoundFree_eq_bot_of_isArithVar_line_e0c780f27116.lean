-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_eq_bot_of_isArithVar_line_e0c780f27116
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:47:07.929946+00:00
-- url     : https://prove2.me/submissions/fdc9cfb8-c50a-46bd-8352-eb2e4142086b

import Mathlib
import Definitions.hex_30.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsProjLineAmple
import Definitions.hex_48.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ProjLineDim
import Theorems.hex_a2.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ringKrullDim_mRing_line_cddd222619d7
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open scoped nonZeroDivisors
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
theorem _root_.solution {W : Ideal (MRing (PBlk 2))} {d : ℕ} (hd : 1 ≤ d)
    (h : IsArithVar W (d + 1)) : W = ⊥ ∧ d = 1 := by
  obtain ⟨-, -, -, hdim⟩ := h
  simp only [Fintype.card_unit] at hdim
  by_cases hW : W = ⊥
  · refine ⟨hW, ?_⟩
    subst hW
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _), ringKrullDim_mRing_line] at hdim
    have h3 : ((3 : ℕ) : WithBot ℕ∞) = ((d + 1 + 1 : ℕ) : WithBot ℕ∞) := hdim
    have : (3 : ℕ) = d + 1 + 1 := by exact_mod_cast h3
    omega
  · exfalso
    obtain ⟨f, hfW, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    have hnzd : f ∈ (MRing (PBlk 2))⁰ := mem_nonZeroDivisors_of_ne_zero hf0
    have hle := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk W) Ideal.Quotient.mk_surjective hnzd
      (Ideal.Quotient.eq_zero_iff_mem.mpr hfW)
    rw [hdim, ringKrullDim_mRing_line] at hle
    have h4 : ((d + 1 + 1 + 1 : ℕ) : WithBot ℕ∞) ≤ ((3 : ℕ) : WithBot ℕ∞) := by exact_mod_cast hle
    have : d + 1 + 1 + 1 ≤ 3 := by exact_mod_cast h4
    omega
end GroundTheory.Heights₂.Heights.LowerBoundFree

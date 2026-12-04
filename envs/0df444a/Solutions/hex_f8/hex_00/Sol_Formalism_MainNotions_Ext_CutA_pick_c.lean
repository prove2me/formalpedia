-- Prove2me | solution 1 for Formalism.MainNotions.Ext.CutA.pick_c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:32:19.123005+00:00
-- url     : https://prove2.me/submissions/b87d39fe-ab02-460d-8f81-0390a3a51f90

import Definitions.hex_18.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpUnitsDense
import Definitions.hex_35.hex_44.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormula
import Definitions.hex_69.hex_ff.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWHolds
import Definitions.hex_4f.hex_83.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtTransInvHolds
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Theorems.hex_f8.hex_13.Thm_Formalism_MainNotions_Ext_CutA_norm_two_cp
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_00.hex_8e.Thm_PI_RayBoundIQW_HData_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace Formalism.MainNotions.Ext.CutA
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.Ext NumberField
section
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
end
section
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
private lemma sub_le_lemma (x c : ℂ_[p]) (hx : ‖x‖ ≤ 1) (hc : ‖c‖ = 1) : ‖x - c‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx ?_)
  rw [norm_neg, hc]
private lemma sub_unit_lemma_2 (x c : ℂ_[p]) (hx : ‖x‖ < 1) (hc : ‖c‖ = 1) : ‖x - c‖ = 1 := by
  refine le_antisymm (sub_le_lemma x c hx.le hc) (not_lt.mp fun hlt => ?_)
  have h : ‖c‖ ≤ max ‖x‖ ‖-(x - c)‖ := by
    have e : c = x + -(x - c) := by ring
    conv_lhs => rw [e]
    exact IsUltrametricDist.norm_add_le_max _ _
  rw [norm_neg, hc] at h
  exact absurd h (not_le.mpr (max_lt hx hlt))
end
section
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
end
section
variable {p : ℕ} [Fact p.Prime]
end
end Formalism.MainNotions.Ext.CutA
end

set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.Ext NumberField
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
namespace Formalism.MainNotions.Ext.CutA
theorem _root_.solution (hp : p ≠ 2) (x y : ℂ_[p]) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : ¬ (‖x‖ = 1 ∧ ‖y‖ = 1)) :
    ∃ c : ℂ_[p], (c = 1 ∨ c = -1) ∧ ‖x - c‖ = 1 ∧ ‖y - c‖ = 1 := by
  have hn1 : ‖(1 : ℂ_[p])‖ = 1 := norm_one
  have hnm1 : ‖(-1 : ℂ_[p])‖ = 1 := by rw [norm_neg, norm_one]
  have hboth : ∀ z : ℂ_[p], ‖z‖ ≤ 1 → ‖z - 1‖ = 1 ∨ ‖z - (-1)‖ = 1 := by
    intro z hz
    by_contra hc
    push_neg at hc
    have h1 : ‖z - 1‖ < 1 := lt_of_le_of_ne (sub_le_lemma z 1 hz hn1) hc.1
    have h2 : ‖z - (-1)‖ < 1 := lt_of_le_of_ne (sub_le_lemma z (-1) hz hnm1) hc.2
    have h3 : ‖(2 : ℂ_[p])‖ ≤ max ‖z - (-1)‖ ‖-(z - 1)‖ := by
      have e : (2 : ℂ_[p]) = (z - (-1)) + -(z - 1) := by ring
      conv_lhs => rw [e]
      exact IsUltrametricDist.norm_add_le_max _ _
    rw [norm_neg, norm_two_cp hp] at h3
    exact absurd h3 (not_le.mpr (max_lt h2 h1))
  have hxy' : ‖x‖ < 1 ∨ ‖y‖ < 1 := by
    by_contra hc
    push_neg at hc
    exact hxy ⟨le_antisymm hx hc.1, le_antisymm hy hc.2⟩
  rcases hxy' with hx1 | hy1
  · rcases hboth y hy with h | h
    · exact ⟨1, Or.inl rfl, sub_unit_lemma_2 x 1 hx1 hn1, h⟩
    · exact ⟨-1, Or.inr rfl, sub_unit_lemma_2 x (-1) hx1 hnm1, h⟩
  · rcases hboth x hx with h | h
    · exact ⟨1, Or.inl rfl, h, sub_unit_lemma_2 y 1 hy1 hn1⟩
    · exact ⟨-1, Or.inr rfl, h, sub_unit_lemma_2 y (-1) hy1 hnm1⟩
end Formalism.MainNotions.Ext.CutA

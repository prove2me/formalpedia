-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.ltPolyIter_monic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:44:49.359021+00:00
-- url     : https://prove2.me/submissions/3f64608b-c012-4eba-b93b-92c497469532

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Theorems.hex_b1.hex_71.Thm_GroundTheory_LocalField_FormalGroup_ltPolyIter_zero
import Theorems.hex_d2.hex_15.Thm_GroundTheory_LocalField_FormalGroup_ltPolyIter_succ
import Theorems.hex_98.hex_9e.Thm_GroundTheory_LocalField_FormalGroup_ltPoly_monic
import Theorems.hex_5d.hex_ed.Thm_GroundTheory_LocalField_FormalGroup_natDegree_ltPoly
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution (π : 𝒪[K]) (n : ℕ) : (ltPolyIter π n).Monic ∧
    (ltPolyIter π n).natDegree = Nat.card 𝓀[K] ^ n := by
  induction n with
  | zero => exact ⟨monic_X, by simp [ltPolyIter_zero]⟩
  | succ n ih =>
    have hq := one_lt_card_residueField' K
    have hd : (ltPolyIter π n).natDegree ≠ 0 := by
      rw [ih.2]
      exact pow_ne_zero _ (by omega)
    refine ⟨(ltPoly_monic π).comp ih.1 hd, ?_⟩
    rw [ltPolyIter_succ, natDegree_comp, natDegree_ltPoly, ih.2, pow_succ, mul_comm]
end GroundTheory.LocalField.FormalGroup

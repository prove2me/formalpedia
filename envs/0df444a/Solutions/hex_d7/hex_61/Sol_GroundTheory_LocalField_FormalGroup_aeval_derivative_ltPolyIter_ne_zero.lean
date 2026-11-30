-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.aeval_derivative_ltPolyIter_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:47:12.752608+00:00
-- url     : https://prove2.me/submissions/83cd54b3-a469-4295-abca-59fe4c8d887b

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Theorems.hex_b1.hex_71.Thm_GroundTheory_LocalField_FormalGroup_ltPolyIter_zero
import Theorems.hex_d2.hex_15.Thm_GroundTheory_LocalField_FormalGroup_ltPolyIter_succ
import Theorems.hex_74.hex_fe.Thm_GroundTheory_LocalField_FormalGroup_aeval_derivative_ltPoly_ne_zero
import Theorems.hex_14.hex_be.Thm_GroundTheory_LocalField_FormalGroup_valuation_aeval_ltPolyIter_lt_one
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
variable {L : Type*} [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]
variable {π : 𝒪[K]}
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution (hπ : Irreducible π) (n : ℕ) {z : L}
    (hz : valuation L z < 1) :
    aeval z (derivative ((ltPolyIter π n).map (algebraMap 𝒪[K] K))) ≠ 0 := by
  induction n with
  | zero => simp [ltPolyIter_zero]
  | succ n ih =>
    rw [ltPolyIter_succ, Polynomial.map_comp, derivative_comp, map_mul, aeval_comp]
    exact mul_ne_zero ih
      (aeval_derivative_ltPoly_ne_zero hπ (valuation_aeval_ltPolyIter_lt_one n hz))
end GroundTheory.LocalField.FormalGroup

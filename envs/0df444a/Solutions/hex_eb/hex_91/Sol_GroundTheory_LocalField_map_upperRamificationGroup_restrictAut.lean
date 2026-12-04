-- Prove2me | solution 1 for GroundTheory.LocalField.map_upperRamificationGroup_restrictAut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:10:45.810337+00:00
-- url     : https://prove2.me/submissions/8cd03aaa-126c-4646-9e48-0f589f2d1bc8

import Mathlib
import Definitions.hex_f4.hex_82.Def_GroundTheory_LocalFields_UpperNumbering
import Definitions.hex_5a.hex_b4.Def_GroundTheory_LocalFields_LubinTateTowerMaps
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Theorems.hex_54.hex_36.Thm_GroundTheory_LocalField_coe_integerAlgEquivOfAlgEquiv_apply
import Theorems.hex_f7.hex_45.Thm_GroundTheory_LocalField_map_upperRamificationGroup_autCongr
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_6e.hex_c4.Thm_GroundTheory_LocalField_herbrandPhiOrderIso_apply
import Theorems.hex_d7.hex_10.Thm_GroundTheory_LocalField_herbrandPhi_herbrandPsi
import Theorems.hex_a8.hex_04.Thm_GroundTheory_LocalField_herbrandPsi_herbrandPhi
import Theorems.hex_9c.hex_68.Thm_GroundTheory_LocalField_herbrandPsi_zero
import Theorems.hex_41.hex_1c.Thm_GroundTheory_LocalField_lowerIndex_inv
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_75.hex_98.Thm_GroundTheory_LocalField_map_upperRamificationGroup
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_20.hex_40.Thm_GroundTheory_LocalField_restrictAut_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_54.hex_03.Thm_GroundTheory_LocalField_upperRamificationGroup_herbrandPhi
import Theorems.hex_d8.hex_72.Thm_GroundTheory_LocalField_upperRamificationGroup_zero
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
attribute [local simp] GroundTheory.LocalField.herbrandPhiOrderIso_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhi_herbrandPsi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_herbrandPhi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_zero
attribute [local simp] GroundTheory.LocalField.lowerIndex_inv
attribute [local simp] GroundTheory.LocalField.lowerIndex_one
attribute [local simp] GroundTheory.LocalField.lowerIndex_restrictScalars
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_herbrandPhi
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_zero


attribute [local simp] GroundTheory.LocalField.coe_integerAlgEquivOfAlgEquiv_apply

set_option autoImplicit false
noncomputable section
open ValuativeRel IsDiscreteValuationRing
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
  {L M : IntermediateField K Ω} [FiniteDimensional K L] [FiniteDimensional K M] [IsGalois K L]
  [IsGalois K M]
namespace GroundTheory.LocalField
theorem _root_.solution (h : L ≤ M) (v : ℝ) :
    (upperRamificationGroup K M v).map (restrictAut h) = upperRamificationGroup K L v := by
  set R := IntermediateField.restrict h
  let e : L ≃ₐ[K] R := IntermediateField.restrictAlgEquiv h
  have : IsGalois K R := IsGalois.of_algEquiv e
  have hH := map_upperRamificationGroup (K := K) (L := M) R v
  have hT := map_upperRamificationGroup_autCongr e.symm v
  have key : ∀ y : R, ((e.symm y : L) : Ω) = ((y : M) : Ω) := fun y => by
    conv_rhs => rw [← e.apply_symm_apply y]
    rfl
  have hcomp : (e.symm.autCongr : (R ≃ₐ[K] R) →* (L ≃ₐ[K] L)).comp
      (AlgEquiv.restrictNormalHom R) = restrictAut h := by
    ext σ x
    rw [restrictAut_apply]
    show ((e.symm ((σ.restrictNormal R) (e x)) : L) : Ω) = _
    rw [key]
    have h1 := AlgEquiv.restrictNormal_commutes σ R (e x)
    have h2 : (algebraMap R M (σ.restrictNormal R (e x)) : M) = ((σ.restrictNormal R (e x) : R) : M) :=
      rfl
    rw [← h2, h1]
    rfl
  rw [← hT, ← hH, Subgroup.map_map, hcomp]
end GroundTheory.LocalField

-- Prove2me | solution 1 for GroundTheory.ProfCoh.sPresentation_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:04:10.953484+00:00
-- url     : https://prove2.me/submissions/b6a32765-44a9-4f0b-81ba-1c2e992e00f3

import Mathlib
import Definitions.hex_19.hex_c7.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSUnram
import Definitions.hex_29.hex_cc.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSPresentation
import Theorems.hex_60.hex_02.Thm_GroundTheory_ProfCoh_valued_finiteProj
import Theorems.hex_29.hex_d7.Thm_GroundTheory_ProfCoh_mem_unitsLevel_zero_iff
import Theorems.hex_a6.hex_ae.Thm_GroundTheory_ProfCoh_valued_localUniformizer_zpow
import Theorems.hex_3a.hex_14.Thm_GroundTheory_ProfCoh_finiteProj_placesIdele
import Theorems.hex_2e.hex_8b.Thm_GroundTheory_ProfCoh_divisorExponent_of_not_mem
import Theorems.hex_19.hex_03.Thm_GroundTheory_ProfCoh_divisorExponent_of_mem
import Theorems.hex_ba.hex_02.Thm_GroundTheory_ProfCoh_finiteProj_divisorIdele
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective
import Theorems.hex_ca.hex_97.Thm_GroundTheory_LocalField_FormalGroup_IdealPoint_val_injective
import Theorems.hex_d5.hex_14.Thm_GroundTheory_LocalField_NormalLatticeData_val_injective
import Theorems.hex_49.hex_d7.Thm_GroundTheory_ProfCoh_SIdeleClassGroupPos_mk_surjective
import Theorems.hex_ac.hex_6d.Thm_GroundTheory_ProfCoh_SIdeleClassGroup_mk_surjective
import Theorems.hex_e1.hex_e6.Thm_GroundTheory_ProfCoh_mem_unitsOutside
import Theorems.hex_53.hex_44.Thm_GroundTheory_ProfCoh_sPresentation_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup Function
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
variable (S)
namespace GroundTheory.ProfCoh
theorem _root_.solution [Finite S] : Surjective (sPresentation S) := by
  intro c
  obtain ⟨x, rfl⟩ := SIdeleClassGroup.mk_surjective S c
  let D : sDivisor S := Finsupp.ofSupportFinite (fun v ↦ ord v.1 x) (by
    refine ((eventually_ord_eq_zero x).preimage Subtype.val_injective.injOn).subset ?_
    intro v hv
    exact hv)
  have hD : ∀ v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}, D v = ord v.1 x := fun v ↦ rfl
  refine ⟨(fun w ↦ finiteProj w.1 x, Multiplicative.ofAdd D), ?_⟩
  rw [sPresentation_apply]
  apply (QuotientGroup.eq (s := sIdeleSubgroup S)).2
  refine Subgroup.mem_sup_right (mem_unitsOutside.2 ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩)
  · rw [map_mul, map_inv, map_mul, finiteProj_placesIdele, dif_pos hv, toAdd_ofAdd,
      finiteProj_divisorIdele, divisorExponent_of_mem _ hv, zpow_zero, mul_one, inv_mul_cancel]
  · rw [mem_unitsLevel_zero_iff, map_mul, map_inv, map_mul, finiteProj_placesIdele, dif_neg hv,
      toAdd_ofAdd, finiteProj_divisorIdele, divisorExponent_of_not_mem _ hv, hD, one_mul,
      Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, valued_localUniformizer_zpow,
      valued_finiteProj]
    exact inv_mul_cancel₀ WithZero.exp_ne_zero
end GroundTheory.ProfCoh

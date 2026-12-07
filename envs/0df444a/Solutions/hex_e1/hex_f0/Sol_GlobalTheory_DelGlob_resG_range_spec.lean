-- Prove2me | solution 1 for GlobalTheory.DelGlob.resG_range_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:42:39.349727+00:00
-- url     : https://prove2.me/submissions/7e5d510f-985d-44f4-80b3-f04e9fc3c887

import Mathlib
import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_02.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResGRangeSpec
import Theorems.hex_6e.hex_0c.Thm_GlobalTheory_DelGlob_ResRange_resG_apply
import Theorems.hex_d7.hex_26.Thm_GlobalTheory_DelGlob_ResRange_resG_injective
import Theorems.hex_21.hex_64.Thm_GlobalTheory_DelGlob_ResRange_mem_range_iff
import Theorems.hex_5e.hex_60.Thm_GlobalTheory_DelGlob_ResRange_index_range
import Theorems.hex_1e.hex_a2.Thm_GlobalTheory_DelGlob_ResRange_isOpen_map
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cc.hex_30.Thm_GlobalTheory_DelGlob_Inh_resG_injective
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_34.hex_59.Thm_GlobalTheory_WeilRestrict_resG_apply
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeilRestrict.resG_apply



set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.DelEps GlobalTheory.DelGlob
open GroundTheory.Global (HeckeCharacter localAdelicChar)
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.DelGlob
namespace GlobalTheory.DelGlob
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] (K : Type) [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω] (L : Type) [Field L] [NumberField L] [Algebra L Ω] [IsAlgClosure L Ω] [Algebra K L] [IsScalarTower K L Ω], Function.Injective (resG K L Ω) ∧ (∀ (τ : G L Ω) (z : Ω), resG K L Ω τ z = τ z) ∧ (∀ σ : G K Ω, σ ∈ (resG K L Ω).range ↔ ∀ x : L, σ (algebraMap L Ω x) = algebraMap L Ω x) ∧ IsOpen ((resG K L Ω).range : Set (G K Ω)) ∧ (resG K L Ω).range.index = Module.finrank K L ∧ ∀ N : Subgroup (G L Ω), IsOpen (N : Set (G L Ω)) → IsOpen (N.map (resG K L Ω) : Set (G K Ω)) := by
  intro Ω _ K _ _ _ _ L _ _ _ _ _ _
  refine ⟨ResRange.resG_injective Ω K L, ResRange.resG_apply Ω K L, ResRange.mem_range_iff Ω K L, ?_,
    ResRange.index_range Ω K L, ResRange.isOpen_map Ω K L⟩
  have h := ResRange.isOpen_map Ω K L ⊤ isOpen_univ
  rwa [← MonoidHom.range_eq_map] at h
end GlobalTheory.DelGlob

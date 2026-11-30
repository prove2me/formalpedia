-- Prove2me | solution 1 for GlobalTheory.EtC.TensQis.res_tInl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:01:12.041577+00:00
-- url     : https://prove2.me/submissions/47bddae0-6f74-4f49-9ec4-d60e7fe33f56

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_d7.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafComplexMappingConeAcyclicOfQuasiIso
import Definitions.hex_c1.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AcyclicTensorAcyclicFlatEtaleComplexStatement
import Definitions.hex_2f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorFlatComplexPreservesQuasiIso
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TensQis
open scoped DirectSum TensorProduct
variable {R : Type} [CommRing R] {I I' J T T' : Cx R}
namespace GlobalTheory.EtC.TensQis
theorem _root_.solution (f : I ⟶ I') {V U : Scheme.{0}} (g : V ⟶ U) (w : ℤ) (x : Tens I J U (w + 1)) :
    Tens.res g w (tInl f U w x) = tInl f V w (Tens.res g (w + 1) x) := by
  have : (Tens.res g w ∘ₗ tInl f U w : Tens I J U (w + 1) →ₗ[ULift.{1} R] Tens (mappingCone f) J V w) =
      tInl f V w ∘ₗ Tens.res g (w + 1) := by
    refine DirectSum.linearMap_ext _ fun p => TensorProduct.ext' fun a b => ?_
    obtain ⟨⟨s, t⟩, hp⟩ := p
    simp only [LinearMap.comp_apply, tInl, Tens.res, DirectSum.toModule_lof, DirectSum.lmap_lof, TensorProduct.map_tmul,
      LinearMap.id_apply]
    congr 1
    change Sec.res g (Sec.map ((mappingCone.inl f).v s (s - 1) (by omega)) a) ⊗ₜ[ULift.{1} R] Sec.res g b =
      Sec.map ((mappingCone.inl f).v s (s - 1) (by omega)) (Sec.res g a) ⊗ₜ[ULift.{1} R] Sec.res g b
    rw [sm_res]
  exact congrArg (fun k => k x) this
end GlobalTheory.EtC.TensQis

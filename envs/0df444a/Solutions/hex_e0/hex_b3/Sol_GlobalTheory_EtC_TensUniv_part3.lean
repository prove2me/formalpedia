-- Prove2me | solution 1 for GlobalTheory.EtC.TensUniv.part3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:53:29.893352+00:00
-- url     : https://prove2.me/submissions/2b8cfec9-d9b3-4d92-b2dc-a4aef092955b

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlue
import Definitions.hex_dd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SheafComplexPairingTensorUniversalPropertyStatement
import Definitions.hex_96.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTensorUniversalProperty
import Theorems.hex_8a.hex_fc.Thm_P2M_GlobalTheory_EtC_TensUniv_map_comp__c51c64b969a9
import Theorems.hex_43.hex_6f.Thm_GlobalTheory_EtC_TensUniv_res_map
import Theorems.hex_e9.hex_0f.Thm_P2M_GlobalTheory_EtC_TensUniv_map_add__8e42af80567e
import Theorems.hex_46.hex_b9.Thm_GlobalTheory_EtC_TensUniv_map_usmul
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
open scoped DirectSum TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TensUniv
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC.TensUniv
theorem _root_.solution {I J K K' : Cx R} (τ : Pair I J K) (u : K ⟶ K') : ∃ ν : Pair I J K', τ.Compat ν (𝟙 I) (𝟙 J) u := by
  refine ⟨⟨fun U s t w h => (τ.mul U s t w h).compr₂ ((u.f w).hom.app (op U)).hom, ?_, ?_⟩, ?_⟩
  · intro V U g s t w h a b
    simp only [LinearMap.compr₂_apply]
    exact (res_map (u.f w) g _).trans (congrArg _ (τ.nat g s t w h a b))
  · intro U s t w h a b
    simp only [LinearMap.compr₂_apply]
    have hu : ∀ z : Sec (K.X w) U,
        Sec.map (K'.d w (w + 1)) (Sec.map (u.f w) z) = Sec.map (u.f (w + 1)) (Sec.map (K.d w (w + 1)) z) := by
      intro z
      rw [← map_comp', ← map_comp', u.comm]
    refine (hu _).trans ?_
    rw [τ.leibniz, map_add', map_usmul]
  · intro U s t w h a b
    rfl
end GlobalTheory.EtC.TensUniv

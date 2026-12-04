-- Prove2me | solution 2 for GlobalTheory.HeisThetaF.smul_eq_zero_of_finPartF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:35:50.597726+00:00
-- url     : https://prove2.me/submissions/32a7e58d-0cbd-4843-9f26-7e2690878ec2

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_e1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionHeisenbergInvariant
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.HeisThetaF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.HeisThetaF
theorem _root_.solution {z : AEF F E} (hz : finPartF F E z = 0) : (pairA F 0 1) • z = 0 := by
  have key : ∀ z : AEF F E,
      (pairA F 0 1) • z = LinearMap.rTensor E (LinearMap.inr F (Ainf F) (Af F)) (finPartF F E z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, map_zero]; rfl
    | tmul a e =>
      have h1 : finPartF F E (a ⊗ₜ[F] e) = sndA F a ⊗ₜ[F] e := Algebra.TensorProduct.map_tmul _ _ _ _
      rw [TensorProduct.smul_tmul', h1, LinearMap.rTensor_tmul]
      congr 1
      refine Prod.ext ?_ ?_
      · show 0 * a.1 = 0
        rw [zero_mul]
      · show 1 * a.2 = a.2
        rw [one_mul]
    | add x y hx hy => rw [smul_add, hx, hy, map_add, map_add]; rfl
  rw [key, hz, map_zero]; rfl
end GlobalTheory.HeisThetaF

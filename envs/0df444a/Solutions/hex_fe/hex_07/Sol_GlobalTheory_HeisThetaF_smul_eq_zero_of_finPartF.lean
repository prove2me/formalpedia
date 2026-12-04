-- Prove2me | solution 1 for GlobalTheory.HeisThetaF.smul_eq_zero_of_finPartF
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T18:10:58.702161+00:00
-- url     : https://prove2.me/submissions/b3141374-00d5-4c54-a099-1940f5f1f89c

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_e1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionHeisenbergInvariant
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
theorem solution {z : AEF F E} (hz : finPartF F E z = 0) : (pairA F 0 1) • z = 0 := by
  let L2 : Af F →ₗ[F] AF F :=
    { toFun := fun x => pairA F 0 x
      map_add' := fun x y => Prod.ext (add_zero (0 : Ainf F)).symm rfl
      map_smul' := fun c x => Prod.ext (smul_zero c).symm rfl }
  have key : ∀ z : AEF F E, pairA F 0 1 • z = TensorProduct.map L2 LinearMap.id (finPartF F E z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have h1 : pairA F 0 1 • a = L2 (sndA F a) := Prod.ext (zero_mul _) (one_mul _)
      rw [TensorProduct.smul_tmul', h1]
      rfl
    | add x y hx hy => rw [smul_add, hx, hy, map_add, map_add]
  rw [key, hz, map_zero]

-- Prove2me | solution 2 for GlobalTheory.Mem.ReadEx.map_idF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:48:11.199373+00:00
-- url     : https://prove2.me/submissions/b08a409a-595f-4122-be7f-0e5e6351cadd

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_af.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqOfMapEq
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Theorems.hex_3a.hex_8c.Thm_GlobalTheory_Mem_ReadEx_continuous_of_congSet
import Theorems.hex_e6.hex_b9.Thm_GlobalTheory_Mem_ReadEx_exists_congN
import Theorems.hex_7b.hex_db.Thm_GlobalTheory_Mem_ReadEx_finF_mem_congN
import Theorems.hex_2d.hex_bc.Thm_GlobalTheory_Mem_ReadEx_toIdl_finF_local
import Theorems.hex_67.hex_39.Thm_GlobalTheory_Mem_Chr_Determ_eq_one_of_components


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
open Formalism.L2.DIV (AfE RInt congN congU intU suppAt inertAt wildAt ratId idF GoodPl)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ReadEx
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.Mem.ReadEx
theorem _root_.solution {ξ : HChar E} (ht : ∀ P, ξ.TameAt P) (hF : ξ.TrivOn F) (b : (FiniteAdeleRing (𝓞 F) F)ˣ) :
    ξ.1 (toIdl F E (idF F E b)) = 1 := by
  obtain ⟨N, hN, h⟩ := exists_congN (F := F) ht
  let ψ : Ideles F →* ℂˣ := ξ.1.comp ((toIdl F E).comp (finF F E))
  have hψ : Continuous ψ := continuous_of_congSet ψ N fun a ha => h _ (finF_mem_congN hN ha)
  refine Determ.eq_one_of_components hψ (fun v k => ?_) (fun k => ?_)
    (Units.map (MonoidHom.inr (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)) b)
  · have h1 := hF.1 v k
    rw [HChar.resFin, MonoidHom.finsetProd_apply] at h1
    show ξ.1 (toIdl F E (finF F E (localIdele F v (atFin v k)))) = 1
    rw [toIdl_finF_local, locF, map_prod]
    exact h1
  · rw [infDiag, MonoidHom.finsetProd_apply, map_prod]
    refine Finset.prod_eq_one fun w _ => ?_
    have h1 : finF F E (((infIdele F w).comp (atInf w)) k) = 1 := Units.ext rfl
    show ξ.1 (toIdl F E (finF F E (((infIdele F w).comp (atInf w)) k))) = 1
    rw [h1, map_one, map_one]
end GlobalTheory.Mem.ReadEx

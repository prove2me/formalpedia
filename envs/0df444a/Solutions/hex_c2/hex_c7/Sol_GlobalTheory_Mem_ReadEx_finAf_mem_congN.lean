-- Prove2me | solution 1 for GlobalTheory.Mem.ReadEx.finAf_mem_congN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:28:03.04035+00:00
-- url     : https://prove2.me/submissions/e56d748a-543a-46a4-b3be-a79356bb7778

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_af.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqOfMapEq
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_Mem_ReadEx_toIdl_finAf
import Theorems.hex_9e.hex_cc.Thm_GlobalTheory_Mem_ReadEx_mem_intU_iff
import Theorems.hex_5f.hex_38.Thm_GlobalTheory_Mem_ReadEx_mem_congN_iff
import Theorems.hex_03.hex_c6.Thm_GlobalTheory_Mem_ReadEx_inv_mul_mul_nat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_77.hex_76.Thm_GlobalTheory_Mem_Col2_mem_rInt_iff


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
theorem _root_.solution {N : ℕ} (hN : 0 < N) {a : Ideles E} (ha : a ∈ congSet E N) : finAf F E a ∈ congN F E N := by
  rw [mem_congN_iff, mem_intU_iff, toIdl_finAf]
  refine ⟨ha.1, (afIso F E).symm (algebraMap E _ (N : E)⁻¹ * ((a : AdeleRing (𝓞 E) E).2 - 1)), ?_, ?_⟩
  · rw [mem_rInt_iff, RingEquiv.apply_symm_apply]
    exact ha.2
  · apply (afIso F E).injective
    rw [map_mul, RingEquiv.apply_symm_apply, map_natCast, inv_mul_mul_nat hN, map_sub, map_one, afIso_finAf]
end GlobalTheory.Mem.ReadEx

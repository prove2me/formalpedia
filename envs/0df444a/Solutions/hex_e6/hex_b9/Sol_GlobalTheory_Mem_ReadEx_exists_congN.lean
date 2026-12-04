-- Prove2me | solution 1 for GlobalTheory.Mem.ReadEx.exists_congN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:10:44.373023+00:00
-- url     : https://prove2.me/submissions/c60f3dff-39d6-4295-aa85-aac88a23e712

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_af.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqOfMapEq
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Theorems.hex_5f.hex_38.Thm_GlobalTheory_Mem_ReadEx_mem_congN_iff
import Theorems.hex_37.hex_92.Thm_GlobalTheory_Mem_ReadEx_valued_le_of_pow
import Theorems.hex_d7.hex_8e.Thm_GlobalTheory_Mem_ReadEx_map_toIdl_eq_one
import Theorems.hex_9d.hex_03.Thm_GlobalTheory_Mem_UnrAe_finite_ramified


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
theorem _root_.solution {ξ : HChar E} (ht : ∀ P, ξ.TameAt P) :
    ∃ N : ℕ, 0 < N ∧ ∀ y ∈ congN F E N, ξ.1 (toIdl F E y) = 1 := by
  classical
  have hf := UnrAe.finite_ramified ξ
  refine ⟨∏ P ∈ hf.toFinset, Ideal.absNorm P.asIdeal, Finset.prod_pos fun P _ =>
    Nat.pos_of_ne_zero fun h => P.ne_bot (Ideal.absNorm_eq_zero_iff.1 h), fun y hy => ?_⟩
  obtain ⟨h1, c, hc, e⟩ := (mem_congN_iff _ y).1 hy
  refine map_toIdl_eq_one ht h1 fun P hP => valued_le_of_pow hc (m := 1) ?_ (by rw [e, pow_one])
  rw [← Finset.mul_prod_erase _ _ (hf.mem_toFinset.2 hP), Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
end GlobalTheory.Mem.ReadEx

-- Prove2me | solution 1 for GlobalTheory.SW.RecSum.mul_mem_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:31:14.640611+00:00
-- url     : https://prove2.me/submissions/cb00ffa2-2dbf-4d5d-b01b-b6c1b3a61ecb

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_09.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructurePropertiesStatement
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Theorems.hex_76.hex_12.Thm_GlobalTheory_SW_TensLat_pure_mem
import Theorems.hex_51.hex_13.Thm_GlobalTheory_SW_TensLat_tens_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.RecSum
open TensLat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
variable {M : ℕ} {Λ : Lt E n} {𝔪 𝔠 : Ideal (𝓞 E)} {N : Lt E r} {y : Matrix (Fin n) (Fin r) E}
namespace GlobalTheory.SW.RecSum
theorem _root_.solution {A B : Lt E r} {γ : Matrix (Fin r) (Fin r) E} (h : ∀ u ∈ A, γ *ᵥ u ∈ B)
    (hy : y ∈ tens Λ A) : y * γᵀ ∈ tens Λ B := by
  refine tens_le (H := (tens Λ B).comap (AddMonoidHom.mk' (fun y => y * γᵀ)
    fun a b => Matrix.add_mul a b _)) (fun v hv u hu => ?_) hy
  change vecMulVec v u * γᵀ ∈ tens Λ B
  rw [vecMulVec_mul, vecMul_transpose]
  exact pure_mem hv (h u hu)
end GlobalTheory.SW.RecSum

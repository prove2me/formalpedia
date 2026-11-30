-- Prove2me | solution 1 for GlobalTheory.SW.RecSum.exists_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:46:12.750748+00:00
-- url     : https://prove2.me/submissions/4e522da2-06bf-4b7b-b0ab-48271a28b0e3

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_09.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructurePropertiesStatement
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Theorems.hex_da.hex_bc.Thm_GlobalTheory_SW_RecSum_cop_mul
import Theorems.hex_83.hex_6f.Thm_GlobalTheory_SW_RecSum_cop_one
import Theorems.hex_d7.hex_81.Thm_GlobalTheory_SW_RecSum_ctr_smul
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_88.hex_78.Thm_GlobalTheory_SW_TensLat_mem_tens_iff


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
theorem _root_.solution (hΛ : Λ ∈ Vset E n M) (hM : (M : 𝓞 E) ∈ 𝔪) (hN : Near X 𝔪 N)
    (hc : IsCoprime 𝔠 𝔪) {u : Matrix (Fin n) (Fin r) E} (hu : ∀ k, u k ∈ X.Λ) :
    ∃ y ∈ tens Λ (𝔠 • N), ∀ k, Cong X 𝔪 (y k) (u k) := by
  obtain ⟨s, hs, h⟩ := what₂ (r := r) hΛ hM
  obtain ⟨t, ht, -, h1⟩ := hN
  obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.1 (hc.mul_left (cop_mul ht hs))
  refine ⟨(a : E) • u, (mem_tens_iff hΛ _ _).2 fun w hw => ?_, fun k => ⟨1, cop_one _, ?_⟩⟩
  · obtain ⟨c, hc', rfl⟩ := Ideal.mem_mul_span_singleton.1 ha
    rw [ctr_smul]
    change (c * (t * s)) • ctr u w ∈ _
    rw [mul_smul, mul_smul]
    exact Submodule.smul_mem_smul hc' (h1 _ ((h _ _).2 hu w hw))
  · change (1 : 𝓞 E) • (a • u k - u k) ∈ _
    rw [one_smul, eq_sub_of_add_eq hab, sub_smul, one_smul, sub_sub_cancel_left]
    exact neg_mem (Submodule.smul_mem_smul hb (hu k))
end GlobalTheory.SW.RecSum

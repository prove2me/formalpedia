-- Prove2me | solution 1 for GlobalTheory.SW.RecSum.mem_of_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:54:34.415048+00:00
-- url     : https://prove2.me/submissions/3888f5b6-388a-433c-bc35-fbbc126fa953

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
import Theorems.hex_f3.hex_19.Thm_GlobalTheory_SW_RecSum_mul_smul_mem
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
    (hc : IsCoprime 𝔠 𝔪) {y y' : Matrix (Fin n) (Fin r) E} (hy : y - y' ∈ tens Λ (𝔠 • N))
    (hk : ∀ k, Cong X 𝔪 (y k) (y' k)) : y - y' ∈ tens Λ ((𝔠 * 𝔪) • N) := by
  obtain ⟨s, hs, h⟩ := what₂ (r := r) hΛ hM
  obtain ⟨t, ht, -, h1⟩ := hN
  choose p hp hq using hk
  have hP : IsCoprime (Ideal.span {∏ k, p k}) 𝔪 := by
    rw [← Ideal.prod_span_singleton]
    exact IsCoprime.prod_left fun k _ => hp k
  rw [mem_tens_iff hΛ] at hy ⊢
  intro w hw
  have h2 := (h (𝔪 • X.Λ) (((∏ k, p k : 𝓞 E) : E) • (y - y'))).2 (fun k => by
    change (∏ k, p k) • (y k - y' k) ∈ _
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), mul_smul]
    exact Submodule.smul_mem _ _ (hq k)) w hw
  rw [ctr_smul] at h2
  have h3 : (t * (s * ∏ k, p k)) • ctr (y - y') w ∈ 𝔪 • N := by
    rw [mul_smul, mul_smul]; exact mul_smul_mem h1 𝔪 h2
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Ideal.isCoprime_iff_exists.1 (hc.mul_left (cop_mul ht (cop_mul hs hP)))
  obtain ⟨c, hc', rfl⟩ := Ideal.mem_mul_span_singleton.1 ha
  rw [← one_smul (𝓞 E) (ctr _ w), ← hab, add_smul]
  refine add_mem ?_ ?_
  · rw [Submodule.mul_smul, mul_smul c]; exact Submodule.smul_mem_smul hc' h3
  · rw [mul_comm, Submodule.mul_smul]; exact Submodule.smul_mem_smul hb (hy w hw)
end GlobalTheory.SW.RecSum

-- Prove2me | solution 1 for GlobalTheory.SW.RecSum.exists_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:25:00.193818+00:00
-- url     : https://prove2.me/submissions/109d044b-bbf9-4800-868d-fa50a759e8b7

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_09.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructurePropertiesStatement
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Theorems.hex_83.hex_6f.Thm_GlobalTheory_SW_RecSum_cop_one
import Theorems.hex_ad.hex_46.Thm_GlobalTheory_SW_RecSum_cong_symm
import Theorems.hex_c2.hex_87.Thm_GlobalTheory_SW_RecSum_cong_trans
import Theorems.hex_d0.hex_20.Thm_GlobalTheory_SW_RecSum_exists_rows
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_SW_RecSum_cop_level
import Theorems.hex_9c.hex_07.Thm_GlobalTheory_SW_RecSum_red_congr
import Theorems.hex_c5.hex_0b.Thm_GlobalTheory_SW_Lev_cong_symm
import Theorems.hex_f8.hex_c9.Thm_GlobalTheory_SW_Lev_cong_trans
import Theorems.hex_fb.hex_d5.Thm_GlobalTheory_SW_Lev_red_congr
import Theorems.hex_a3.hex_34.Thm_GlobalTheory_T_level_structure_properties
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
variable {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {D : Level X} {M : ℕ} {Λ : Lt E n} {L : Lt E r}
namespace GlobalTheory.SW.RecSum
theorem _root_.solution (idx : Fin g ≃ X.Ψ × Fin r) (hs : IsSympl X bas) (he : Even n) (hn : r ≤ n)
    (hM : (M : 𝓞 E) ∈ D.𝔪) (hΛ : Λ ∈ Vset E n M) {N : Lt E r} (hN : Near X D.𝔪 N) :
    ∃ f : D.J → Matrix (Fin n) (Fin r) E,
      (∀ i, f i ∈ tens Λ ((Ideal.span {2} * conjI D.𝔪) • N)) ∧
      (∀ i j, (∀ k, Cong X D.𝔪 (f i k) (f j k)) → i = j) ∧
      (∀ y, D.dat hn y ≠ 0 → ∃ i, ∀ k, Cong X D.𝔪 (y k) (f i k)) ∧ ∀ i, ‖D.dat hn (f i)‖ = 1 := by
  obtain ⟨-, hu, -, -, hlam, -⟩ := GlobalTheory.T.level_structure_properties E r X g bas idx n hs he D hn
  have H : ∀ κ : D.J, ∃ y ∈ tens Λ ((Ideal.span {2} * conjI D.𝔪) • N),
      D.Red (fun i => y (Fin.castLE hn i)) κ ∧ ∀ k : Fin n, r ≤ (k : ℕ) → Cong X D.𝔪 (y k) 0 := by
    intro κ
    choose k' hk' using fun i j => Ideal.Quotient.mk_surjective (I := D.𝔪) (κ.1.1 i j)
    obtain ⟨y, hy, hc⟩ := exists_rows hΛ hM hN (cop_level D)
      (u := fun k => if h : (k : ℕ) < r then ∑ j, k' j ⟨k, h⟩ • D.β j else 0) fun k => by
        split_ifs
        · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (D.β_mem j)
        · exact zero_mem _
    refine ⟨y, hy, ⟨Matrix.of k', by ext i j; exact hk' i j, fun i => ?_⟩, fun k hk => ?_⟩
    · have := hc (Fin.castLE hn i)
      rw [dif_pos (show ((Fin.castLE hn i : Fin n) : ℕ) < r from i.2)] at this
      exact this
    · have := hc k
      rwa [dif_neg (not_lt.2 hk)] at this
  choose f h1 h2 h3 using H
  refine ⟨f, h1, fun i j h => Subtype.ext (hu _ _ _ (h2 i) (red_congr (fun a => h _) (h2 j))),
    fun y hy => ?_, fun i => ?_⟩
  · unfold Level.dat at hy
    split_ifs at hy with h
    swap
    · exact (hy rfl).elim
    obtain ⟨⟨κ, a, ha, hκ⟩, h0⟩ := h
    refine ⟨κ, fun k => ?_⟩
    by_cases hk : (k : ℕ) < r
    · obtain ⟨b, hb, hf⟩ := h2 κ
      refine cong_trans (hκ ⟨k, hk⟩) (cong_trans ⟨1, cop_one _, ?_⟩ (cong_symm (hf ⟨k, hk⟩)))
      rw [one_smul, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [← sub_smul]
      exact Submodule.smul_mem_smul
        (Ideal.Quotient.eq.1 (congrFun (congrFun (ha.trans hb.symm) j) _)) (D.β_mem j)
    · exact cong_trans (h0 k (not_lt.1 hk)) (cong_symm (h3 κ k (not_lt.1 hk)))
  · rw [Level.dat, dif_pos ⟨⟨i, h2 i⟩, h3 i⟩]
    exact hlam _
end GlobalTheory.SW.RecSum

-- Prove2me | solution 1 for GlobalTheory.Dict.SumFree.mem_moved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:12:01.921881+00:00
-- url     : https://prove2.me/submissions/c199c6c2-5d16-4356-9633-51e693261b27

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_52.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SumMovedVacuumTranslatesEqFreeRowTestFunction
import Theorems.hex_98.hex_61.Thm_GlobalTheory_Dict_SumFree_smul_tens
import Theorems.hex_49.hex_dd.Thm_GlobalTheory_Dict_SumFree_tens_shift
import Theorems.hex_34.hex_ef.Thm_GlobalTheory_Dict_SumFree_glue
import Theorems.hex_85.hex_23.Thm_GlobalTheory_Dict_SumFree_rows_loc
import Theorems.hex_1d.hex_14.Thm_GlobalTheory_Dict_SumFree_loc_tens
import Theorems.hex_29.hex_1e.Thm_GlobalTheory_Dict_SumFree_loc_smul
import Theorems.hex_01.hex_df.Thm_GlobalTheory_Dict_SumFree_loc_glue
import Theorems.hex_e6.hex_6b.Thm_GlobalTheory_Dict_SumFree_cong_zero
import Theorems.hex_b1.hex_55.Thm_GlobalTheory_Dict_SumFree_lowD_row
import Theorems.hex_94.hex_b7.Thm_GlobalTheory_Dict_SumFree_conjI_mono
import Theorems.hex_20.hex_2d.Thm_GlobalTheory_Dict_SumFree_nat_mem_conjI
import Theorems.hex_d6.hex_d5.Thm_GlobalTheory_Dict_SumFree_exists_cop
import Theorems.hex_96.hex_01.Thm_GlobalTheory_Dict_SumFree_move
import Theorems.hex_32.hex_9e.Thm_P2M_GlobalTheory_Dict_SumFree_move_move__e6689556b521
import Theorems.hex_21.hex_2c.Thm_GlobalTheory_Dict_SumFree_tens_le_sh
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_50.hex_a3.Thm_GlobalTheory_SW_Lev_coe_bar
import Theorems.hex_a0.hex_97.Thm_GlobalTheory_SW_Lev_mem_conjI
import Theorems.hex_da.hex_bc.Thm_GlobalTheory_SW_RecSum_cop_mul
import Theorems.hex_56.hex_29.Thm_GlobalTheory_SW_RecSum_near_of_mem
import Theorems.hex_30.hex_cb.Thm_GlobalTheory_SW_RecSum_tens_mono
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Dict
open scoped ComplexConjugate Real Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.SumFree
open GlobalTheory.SW.TensLat GlobalTheory.SW.RecSum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
variable {D : SW.Level X} {M : ℕ} {𝔐 𝔍 𝔞 : Ideal (𝓞 E)} {α : 𝓞 E} {Λ Λ' Λ'' : Lt E n}
  {L N : Lt E r} {y : Matrix (Fin n) (Fin r) E}
variable (hM : (M : 𝓞 E) ∈ D.𝔪) (h𝔪 : D.𝔪 = 𝔐 * 𝔍) (hc : IsCoprime 𝔐 𝔍) (h0 : α ≠ 0)
  (hα : Ideal.span {α} = 𝔍 * 𝔞) (h𝔞 : IsCoprime 𝔞 (Ideal.span {(M : 𝓞 E)}))
  (hΛ : Λ ∈ Vset E n M) (hΛ' : Λ' ∈ Vset E n M) (hΛ'' : Λ'' ∈ Vset E n 1)
  (hm : Moves (lowD r n (cc (α : E) / (α : E))) Λ Λ'')
  (h1 : (𝔍 * conjI 𝔍) • Λ'' ≤ Λ') (h2 : (𝔍 * conjI 𝔍) • Λ' ≤ Λ'') (hL : L ∈ D.lats)
include hM h𝔪 hc h0 hα h𝔞 hΛ hΛ' hΛ'' hm h2 hL
namespace GlobalTheory.Dict.SumFree
theorem _root_.solution (hy : y ∈ tens Λ' ((Ideal.span {2} * conjI D.𝔪) • L))
    (hu : ∀ k : Fin n, (k : ℕ) < r → Cong X D.𝔪 (y k) 0)
    (hk : ∀ k : Fin n, r ≤ (k : ℕ) → Cong X 𝔐 (y k) 0) : y ∈ tens Λ'' (D.sh L) := by
  have hJ : D.𝔪 ≤ 𝔍 := h𝔪 ▸ Ideal.mul_le_right
  have hαJ : α ∈ 𝔍 := Ideal.mul_le_left (hα ▸ Ideal.mem_span_singleton_self α)
  have hb : IsCoprime (Ideal.span {Lev.bar α}) D.𝔪 := by
    obtain ⟨a, ha, ha'⟩ := exists_cop h𝔞
    have h3 : IsCoprime (Ideal.span {α}) (conjI D.𝔪) := by
      rw [hα]
      have h4 : IsCoprime (𝔐 * 𝔍) (conjI D.𝔪) := by rw [← h𝔪]; exact D.cop
      refine IsCoprime.mul_left h4.of_mul_left_right ?_
      obtain ⟨x, m, hm, e⟩ := Lev.cop_iff.1 (ha' _ (nat_mem_conjI hM))
      exact Ideal.isCoprime_iff_exists.2 ⟨_, 𝔞.mul_mem_left x ha, m, hm, e⟩
    obtain ⟨x, m, hm, e⟩ := Lev.cop_iff.1 h3
    exact Lev.cop_iff.2 ⟨Lev.bar x, Lev.bar m, Lev.mem_conjI.1 hm, by
      rw [← map_mul, ← map_add, e, map_one]⟩
  obtain ⟨s, hs, h⟩ := loc_tens (y := lowD r n ((α : E) / cc (α : E)) * y) (𝔟 := D.𝔪) hΛ hM
    (near_of_mem hL) fun k => by
      rw [lowD_row]
      split_ifs with hk'
      · rw [one_smul]; exact cong_zero.1 (hu k hk')
      · have h3 : y k ∈ Lev.loc 𝔍 (𝔐 • X.Λ) := by
          obtain ⟨t, ht, h⟩ := rows_loc hΛ' hM (near_of_mem hL) hy k
          exact loc_smul hc ⟨t, (h𝔪 ▸ ht).of_mul_right_right, Submodule.smul_le_right h⟩
        obtain ⟨t, ht, h⟩ := loc_glue hc (cong_zero.1 (hk k (not_lt.1 hk'))) h3
        refine ⟨Lev.bar α * t, cop_mul hb (h𝔪 ▸ ht), ?_⟩
        have e : (Lev.bar α * t) • ((α : E) / cc (α : E)) • y k = α • t • y k := by
          have h4 : (α : E) ≠ 0 := by exact_mod_cast h0
          have h5 : cc (α : E) ≠ 0 := by simpa [cc] using h4
          funext i
          change ((Lev.bar α * t : 𝓞 E) : E) * ((α : E) / cc (α : E) * y k i) =
            (α : E) * ((t : E) * y k i)
          rw [show ((Lev.bar α * t : 𝓞 E) : E) = cc (α : E) * t from by rw [← Lev.coe_bar]; rfl]
          field_simp
        rw [e, h𝔪, mul_comm 𝔐, Submodule.mul_smul]
        exact Submodule.smul_mem_smul hαJ h
  refine glue hs ?_ fun m hm' => tens_le_sh _ (smul_tens hΛ'' hm' (tens_shift h2 ?_))
  · have := move hm (tens_le_sh _ h)
    rwa [Matrix.mul_smul, move_move' h0] at this
  · rw [Submodule.mul_smul]
    exact smul_tens hΛ' (hJ hm') (tens_mono _
      (Submodule.smul_mono_left (Ideal.mul_le_right.trans (conjI_mono hJ))) hy)
end GlobalTheory.Dict.SumFree

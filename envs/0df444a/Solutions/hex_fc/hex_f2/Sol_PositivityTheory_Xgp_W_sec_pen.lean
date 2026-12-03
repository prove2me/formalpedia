-- Prove2me | solution 1 for PositivityTheory.Xgp.W.sec_pen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T23:20:44.846912+00:00
-- url     : https://prove2.me/submissions/f89a0447-5d32-4c2b-80c5-17e863a205c9

import Mathlib
import Definitions.hex_43.hex_15.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsBlockMapInitialVertex
import Definitions.hex_80.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagDiv
import Definitions.hex_1c.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagOrd
import Definitions.hex_93.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagOrdOne
import Definitions.hex_8a.hex_cf.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsMultiHomogMonoX
import Theorems.hex_fb.hex_0d.Thm_PositivityTheory_Xgp_W_div_eq_of_local
import Theorems.hex_03.hex_22.Thm_PositivityTheory_Xgp_W_exists_point
import Theorems.hex_a3.hex_54.Thm_PositivityTheory_Xgp_W_isMultiHomog_monoX
import Theorems.hex_e4.hex_b7.Thm_PositivityTheory_Xgp_W_aeval_monoX
import Theorems.hex_8b.hex_79.Thm_PositivityTheory_Xgp_W_aeval_monoX_ne
import Theorems.hex_f4.hex_f4.Thm_PositivityTheory_Xgp_W_chartMono_mul
import Theorems.hex_a4.hex_dc.Thm_P2M_RH_PositivityTheory_Xgp_W_chartMono_ne_a590bf730f735fdb
import Theorems.hex_9d.hex_b1.Thm_PositivityTheory_Xgp_W_exists_rel
import Theorems.hex_af.hex_42.Thm_PositivityTheory_Xgp_W_congr_aeval
import Theorems.hex_41.hex_64.Thm_P2M_PositivityTheory_Xgp_W_PenFrame__A_57623c47f255
import Theorems.hex_a3.hex_63.Thm_PositivityTheory_Xgp_W_local_data
import Theorems.hex_6a.hex_d8.Thm_PositivityTheory_Xgp_W_isPt_diag
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_unique
import Theorems.hex_93.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_aeval_comp_ringHom
import Theorems.hex_e9.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_coord_ne
import Theorems.hex_80.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_inv
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_unique
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_3b.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_ChartLatSection_aeval_eq_zero_of_mem_a3afea90a62b
import Theorems.hex_bf.hex_95.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_relevant_99031b883ef8
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_f4.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_mul_92fa4aba8533
import Theorems.hex_21.hex_41.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_mul_0d39b8f19b1f
import Theorems.hex_d5.hex_86.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_sub_d1cc7c10540b
import Theorems.hex_cb.hex_13.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenSecDomain_exists_point_c551114588d5
import Theorems.hex_c1.hex_6b.Thm_P2M_PositivityTheory_Xgp_W_aeval_scale__d1a2c7e0a7a4
import Theorems.hex_4b.hex_1f.Thm_PositivityTheory_Xgp_W_HasVal_inv
import Theorems.hex_f5.hex_f8.Thm_PositivityTheory_Xgp_W_HasVal_ne_zero
import Theorems.hex_69.hex_cc.Thm_PositivityTheory_Xgp_W_HasVal_pull
import Theorems.hex_1f.hex_03.Thm_PositivityTheory_Xgp_W_IsPt_aeval_ne
import Theorems.hex_93.hex_5b.Thm_PositivityTheory_Xgp_W_IsPt_comp
import Theorems.hex_27.hex_1b.Thm_PositivityTheory_Xgp_W_IsPt_coord_ne
import Theorems.hex_d0.hex_1c.Thm_PositivityTheory_Xgp_W_aeval_ratioPt
import Theorems.hex_7e.hex_75.Thm_PositivityTheory_Xgp_W_hasVal_ratio
import Theorems.hex_f2.hex_b9.Thm_PositivityTheory_Xgp_W_hasVal_self_eq
import Theorems.hex_ce.hex_20.Thm_PositivityTheory_Xgp_W_isBlockMap_initial_vertex
import Theorems.hex_37.hex_8c.Thm_PositivityTheory_Xgp_W_isPt_self
import Theorems.hex_7c.hex_a5.Thm_PositivityTheory_Xgp_W_mCoordIdeal_le_of_homog
import Theorems.hex_a5.hex_ac.Thm_PositivityTheory_Xgp_W_pen_le_zero
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
attribute [local instance 2000] PositivityTheory.Xgp.W.intAlg5
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph.GenIdeal GlobalTheory.CompanionTheory.Ar.PB.WSq
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
open GroundTheory.Heights₂.Heights.Inter
variable {y : (Σ k, ι k) → Φ} {k₀ : K} {B : ι k₀ → Φ} {cf : Φ} {e : K → ℤ}
namespace PositivityTheory.Xgp.W
theorem _root_.solution (h0 : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0)
    (hFr : ∀ (E : Type) [Field E] (z : (Σ k, ι k) → E), IsPt y z → ∀ c : ∀ k, ι k, (∀ k, z ⟨k, c k⟩ ≠ 0) →
      Nonempty (PenFrame y k₀ B cf e z c)) :
    ∃ (g h : MRing (iW ι k₀)) (dg dh : Option K → ℕ), IsMultiHomog g dg ∧ IsMultiHomog h dh ∧
      g ∉ mCoordIdeal (penCo y k₀ (fun m => y ⟨k₀, m⟩) B RatFunc.X) ∧
      h ∉ mCoordIdeal (penCo y k₀ (fun m => y ⟨k₀, m⟩) B RatFunc.X) ∧
      (∀ o, (dg o : ℤ) - dh o = totDeg k₀ e o) ∧
      aeval (penCo y k₀ (fun m => y ⟨k₀, m⟩) B RatFunc.X) g =
        RatFunc.X * algebraMap Φ (RatFunc Φ) cf * aeval (penCo y k₀ (fun m => y ⟨k₀, m⟩) B RatFunc.X) h ∧
      divCycle (mCoordIdeal (penCo y k₀ (fun m => y ⟨k₀, m⟩) B RatFunc.X)) g =
        divCycle (mCoordIdeal (penCo y k₀ (fun m => y ⟨k₀, m⟩) B RatFunc.X)) h +
          Finsupp.single (mCoordIdeal (ext2 y k₀ fun m => y ⟨k₀, m⟩)) 1 := by
  set w := penCo y k₀ (fun m => y ⟨k₀, m⟩) B RatFunc.X with hw
  set δ := ext2 y k₀ fun m => y ⟨k₀, m⟩ with hδ
  let φ := algebraMap Φ (RatFunc Φ)
  choose c₀ hc₀ using h0
  let c : ∀ o, iW ι k₀ o := fun o => c₀ (o.getD k₀)
  have hc : ∀ o, δ ⟨o, c o⟩ ≠ 0 := by
    rintro (_ | k)
    · exact hc₀ k₀
    · exact hc₀ k
  have hle : mCoordIdeal w ≤ mCoordIdeal δ := pen_le_zero _ _ _ _
  have hpt : IsPt w δ := ⟨fun o => ⟨c o, hc o⟩, fun f hf => aeval_eq_zero_of_mem (hle hf)⟩
  have hcw : ∀ o, w ⟨o, c o⟩ ≠ 0 := fun o => hpt.coord_ne (hc o)
  obtain ⟨Fr⟩ := hFr Φ y (isPt_self fun k => ⟨c₀ k, hc₀ k⟩) c₀ hc₀
  obtain ⟨η, U, V, Uv, hη, hp, hU, hV, hrel, hσ⟩ := local_data (cf := cf) (e := e) hpt hc Fr
  rw [← hw] at hη hU hV hrel hσ
  have hηv : (Fr.sv * ∑ m, Fr.αv m * (δ ⟨some k₀, m⟩ / δ ⟨some k₀, c (some k₀)⟩)) ≠ 0 := by
    refine mul_ne_zero Fr.sv_ne fun h => ?_
    have := hp (c (some k₀))
    rw [h, mul_zero, div_self (hc _)] at this
    exact one_ne_zero this
  have hV0 : (∑ m, Fr.βv m * (δ ⟨none, m⟩ / δ ⟨none, c none⟩)) = 0 := by
    simp only [← mul_div_assoc, ← Finset.sum_div, hasVal_self_eq (Fr.hβ _)]
    rw [show (∑ m, Fr.β m * δ ⟨none, m⟩) = 0 from Fr.βA, zero_div]
  rw [hV0] at hV
  have hcf : cf ≠ 0 := by
    rintro rfl
    exact Fr.hs.ne_zero (isPt_self fun k => ⟨c₀ k, hc₀ k⟩) Fr.sv_ne (by simp)
  have hσ0 : RatFunc.X * φ cf ≠ 0 := mul_ne_zero RatFunc.X_ne_zero ((map_ne_zero φ).2 hcf)
  obtain ⟨d, n, m, hn, hm, hm0, e1, e2⟩ := hη.mul hV
  let dp : Option K → ℕ := fun o => (totDeg k₀ e o).toNat
  let dm : Option K → ℕ := fun o => (-totDeg k₀ e o).toNat
  have hpm : ∀ o, (dp o : ℤ) - dm o = totDeg k₀ e o := fun o => Int.toNat_sub_toNat_neg _
  have hg := isMultiHomog_mul hn (isMultiHomog_monoX c dp)
  have hh := isMultiHomog_mul hm (isMultiHomog_monoX c dm)
  have hdeg : ∀ o, ((d + dp) o : ℤ) - (d + dm) o = totDeg k₀ e o := fun o => by
    rw [← hpm]; simp
  have hhδ : aeval δ (m * monoX c dm) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hm0 (aeval_monoX_ne hc _)
  have hhw : aeval w (m * monoX c dm) ≠ 0 := hpt.aeval_ne hh hhδ
  have hmono := chartMono_ne hcw (totDeg k₀ e)
  have hq : aeval w (n * monoX c dp) = RatFunc.X * φ cf * aeval w (m * monoX c dm) := by
    rw [map_mul, map_mul, e1, ← hσ, ← chartMono_mul hcw hpm]
    change RatFunc.X * φ cf / _ * _ * _ = _
    field_simp
  set g := n * monoX c dp
  set h := m * monoX c dm
  have hgw : g ∉ mCoordIdeal w := fun hh' => mul_ne_zero hσ0 hhw (hq ▸ aeval_eq_zero_of_mem hh')
  have hΔp : (mCoordIdeal δ).IsPrime := RingHom.ker_isPrime _
  refine ⟨g, h, d + dp, d + dm, hg, hh, hgw, fun hh' => hhw (aeval_eq_zero_of_mem hh'), hdeg, hq, ?_⟩
  refine div_eq_of_local (RingHom.ker_isPrime _) hΔp (CoordinateConeArithVar.relevant δ c hc) hle hgw
    (fun hh' => hhδ (aeval_eq_zero_of_mem hh')) ((mem_iff_of_homog hg).2 (by
      rw [map_mul, e2, mul_zero, zero_mul, zero_mul])) ?_ ?_
  · let J : Ideal (MRing (iW ι k₀)) :=
      { carrier := {f | ∃ u ∉ mCoordIdeal δ, u * f ∈ mCoordIdeal w ⊔ Ideal.span {g}}
        add_mem' := by
          rintro a b ⟨u, hu, hua⟩ ⟨v, hv, hvb⟩
          refine ⟨u * v, fun hm => (hΔp.mem_or_mem hm).elim hu hv, ?_⟩
          have e' : u * v * (a + b) = v * (u * a) + u * (v * b) := by ring
          rw [e']
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hua) (Ideal.mul_mem_left _ _ hvb)
        zero_mem' := ⟨1, fun h1 => hΔp.ne_top ((Ideal.eq_top_iff_one _).2 h1), by simp⟩
        smul_mem' := by
          rintro a b ⟨u, hu, hub⟩
          refine ⟨u, hu, ?_⟩
          rw [smul_eq_mul, mul_left_comm]
          exact Ideal.mul_mem_left _ _ hub }
    refine mCoordIdeal_le_of_homog (J := J) fun f a hf hf0 => ?_
    have pull : ∀ {s v}, HasVal y y s v → φ s ∈ regO w δ := fun h =>
      ⟨_, HasVal.pull (isBlockMap_initial_vertex k₀) φ (y' := w) (z' := δ) rfl h⟩
    let sc : Option K → RatFunc Φ := fun o => o.elim (φ Fr.ε * U) fun k => (φ (y ⟨k, c₀ k⟩))⁻¹
    have hrat : ∀ q, CoordinateConeArithVar.ratioPt w c q ∈ regO w δ := fun q =>
      ⟨_, hasVal_ratio hpt q.2 (c q.1) (hc q.1)⟩
    have hb1 : ∀ m, sc none * (φ ∘ δ) ⟨none, m⟩ = φ (Fr.p m) * U := fun m => by
      rw [Fr.p_eq, map_mul]
      show φ Fr.ε * U * φ (y ⟨k₀, m⟩) = _
      ring
    have hb2 : ∀ k m, sc (some k) * (φ ∘ δ) ⟨some k, m⟩ = CoordinateConeArithVar.ratioPt w c ⟨some k, m⟩ := fun k m => by
      show (φ (y ⟨k, c₀ k⟩))⁻¹ * φ (y ⟨k, m⟩) = φ (y ⟨k, m⟩) / φ (y ⟨k, c₀ k⟩)
      rw [div_eq_mul_inv, mul_comm]
    obtain ⟨-, ρ, hρ, hρe⟩ := congr_aeval (regO w δ) (CoordinateConeArithVar.ratioPt w c)
      (fun q => sc q.1 * (φ ∘ δ) q) V hrat (by
        rintro ⟨_ | k, m⟩
        · exact hb1 m ▸ mul_mem (pull (Fr.hp m)) ⟨_, hU⟩
        · exact hb2 k m ▸ hrat _) (by
        rintro ⟨_ | k, m⟩
        · refine ⟨φ (Fr.r m), pull (Fr.hr m), ?_⟩
          rw [hb1 m, show CoordinateConeArithVar.ratioPt w c ⟨none, m⟩ = _ from hrel m]
          exact add_sub_cancel_left _ _
        · exact ⟨0, zero_mem _, by rw [hb2 k m, sub_self, zero_mul]⟩) f
    rw [aeval_scale' sc _ hf, CPts.aeval_comp_ringHom, hf0, map_zero, mul_zero, sub_zero, aeval_ratioPt hf] at hρe
    obtain ⟨ρv, hρ⟩ := hρ
    obtain ⟨d', n', m', hn', hm', hm0', e1', -⟩ := hρ.mul (hη.inv hpt hηv)
    have hη0 : η ≠ 0 := hη.ne_zero hpt hηv
    refine ⟨m' * monoX c (d + dp) * h, fun hh' => ?_, ?_⟩
    · have := aeval_eq_zero_of_mem hh'
      rw [map_mul, map_mul] at this
      exact mul_ne_zero (mul_ne_zero hm0' (aeval_monoX_ne hc _)) hhδ this
    · have hd : IsMultiHomog (m' * monoX c (d + dp) * h * f - n' * monoX c a * monoX c (d + dm) * g)
          (d' + (d + dp) + (d + dm) + a) := by
        refine isMultiHomog_sub (isMultiHomog_mul (isMultiHomog_mul
          (isMultiHomog_mul hm' (isMultiHomog_monoX _ _)) hh) hf) ?_
        rw [show d' + (d + dp) + (d + dm) + a = d' + a + (d + dm) + (d + dp) by ring]
        exact isMultiHomog_mul (isMultiHomog_mul (isMultiHomog_mul hn' (isMultiHomog_monoX _ _))
          (isMultiHomog_monoX _ _)) hg
      have hP : m' * monoX c (d + dp) * h * f - n' * monoX c a * monoX c (d + dm) * g ∈ mCoordIdeal w := by
        rw [mem_iff_of_homog hd]
        have h1 : aeval w f = aeval w (monoX c a) * (ρ * V) := by
          rw [← hρe, aeval_monoX, ← mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_eq_one fun k _ => by
            rw [← mul_pow, mul_inv_cancel₀ (hcw k), one_pow], one_mul]
        have h2 : RatFunc.X * φ cf = η * V * chartMono w c (totDeg k₀ e) := by
          rw [← hσ]; exact (div_mul_cancel₀ _ hmono).symm
        rw [map_sub, map_mul _ _ f, map_mul _ _ g, map_mul _ _ h, map_mul _ m', map_mul _ (n' * _), map_mul _ n', h1, hq, h2, e1',
          ← chartMono_mul hcw hdeg]
        field_simp
        ring
      have e' : m' * monoX c (d + dp) * h * f = (m' * monoX c (d + dp) * h * f - n' * monoX c a * monoX c (d + dm) * g)
          + n' * monoX c a * monoX c (d + dm) * g := by ring
      rw [e']
      exact Ideal.add_mem _ (Ideal.mem_sup_left hP)
        (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self g)))
  · intro W hW hWr hPW hΔW
    obtain ⟨E, _, z, hz⟩ := exists_point W hW
    choose c' hc' using hWr
    have hc'' : ∀ o, z ⟨o, c' o⟩ ≠ 0 := fun o h => hc' o ((hz _).1 (by rwa [aeval_X]))
    have hzp : IsPt w z := ⟨fun o => ⟨c' o, hc'' o⟩, fun f hf => (hz f).2 (hPW hf)⟩
    have hz0 : IsPt y (z ∘ v₀ k₀) := hzp.comp (isBlockMap_initial_vertex k₀) φ rfl
    obtain ⟨Fr'⟩ := hFr E (z ∘ v₀ k₀) hz0 (fun k => c' (some k)) fun k => hc'' (some k)
    obtain ⟨η', U', V', Uv', hη', hp', hU', hV', hrel', hσ'⟩ := local_data (cf := cf) (e := e) hzp hc'' Fr'
    rw [← hw] at hη' hU' hV' hrel' hσ'
    set U₀ := ∑ m, Fr'.αv m * (z ⟨some k₀, m⟩ / z ⟨some k₀, c' (some k₀)⟩)
    set Vv := ∑ m, Fr'.βv m * (z ⟨none, m⟩ / z ⟨none, c' none⟩)
    have hU₀ : U₀ ≠ 0 := fun h => by
      have := hp' (c' (some k₀))
      rw [h, mul_zero, div_self (hc'' _)] at this
      exact one_ne_zero this
    have hVv : Vv ≠ 0 := fun h => hΔW <| by
      rw [h] at hV'
      have h1 : ∀ m, z ⟨none, m⟩ / z ⟨none, c' none⟩ = Fr'.pv m * Uv' := fun m => by
        refine (hasVal_ratio hzp (k := none) m (c' none) (hc'' none)).unique hzp ?_
        rw [hrel' m]
        simpa only [mul_zero, add_zero] using (((Fr'.hp m).pull (isBlockMap_initial_vertex k₀) φ (y' := w) rfl).mul hU').add
          (((Fr'.hr m).pull (isBlockMap_initial_vertex k₀) φ (y' := w) rfl).mul hV')
      let sc : Option K → E := fun o => o.elim (z ⟨none, c' none⟩ * Uv' / (U₀ * z ⟨some k₀, c' (some k₀)⟩)) fun _ => 1
      have h2 : z = fun q => sc q.1 * ext2 (z ∘ v₀ k₀) k₀ (fun m => (z ∘ v₀ k₀) ⟨k₀, m⟩) q := by
        funext q
        rcases q with ⟨_ | k, m⟩
        · show z ⟨none, m⟩ = z ⟨none, c' none⟩ * Uv' / (U₀ * z ⟨some k₀, c' (some k₀)⟩) * z ⟨some k₀, m⟩
          have a1 := (div_eq_iff (hc'' none)).1 (h1 m)
          have a2 := (div_eq_iff (hc'' (some k₀))).1 (hp' m)
          have a3 := hc'' (some k₀)
          rw [a1, a2]
          field_simp
        · exact (one_mul _).symm
      refine mCoordIdeal_le_of_homog fun f a hf hf0 => (hz f).1 ?_
      rw [h2, aeval_scale' sc _ hf, (isPt_diag hz0).2 f ((mem_iff_of_homog hf).2 hf0), mul_zero]
    obtain ⟨u, u', hu, hu', hm⟩ := exists_rel hzp hc'' (hσ' ▸ hη'.mul hV') hg hh hdeg hq
    refine ⟨u, u', fun h => hu ((hz _).2 h), fun h => ?_, hm⟩
    rw [(hz _).2 h] at hu'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero Fr'.sv_ne hU₀) hVv) (chartMono_ne hc'' _)) hu hu'.symm
end PositivityTheory.Xgp.W

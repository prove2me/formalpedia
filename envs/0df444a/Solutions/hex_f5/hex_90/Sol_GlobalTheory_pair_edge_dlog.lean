-- Prove2me | solution 1 for GlobalTheory.pair_edge_dlog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:39:16.539956+00:00
-- url     : https://prove2.me/submissions/95cda0dc-3737-4682-8c0c-24a9b3fcc4b5

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_13.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EdgeCupProps
import Definitions.hex_1b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgZpMapOfAlgebraic
import Definitions.hex_b9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowUnique
import Definitions.hex_ec.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLogDerivQExpansionModPrimePowOfTranslation
import Definitions.hex_80.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnit
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Geofix
import Definitions.hex_3d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLocalValueOfQuotientAddOfCommonDenominator
import Definitions.hex_dd.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IoConstOfMem
import Definitions.hex_b1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GnFixZeta
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReparametrizationByTowerParameter
import Definitions.hex_58.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelLogCoordsStatement
import Definitions.hex_ba.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveExpansionQuotientLevelOne
import Definitions.hex_44.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesNotZeroDivisorModPrimePow
import Definitions.hex_30.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow
import Definitions.hex_50.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulOfIsPrimitiveIntegralHahnGauss
import Definitions.hex_e4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTranslationInvariantSubfieldIffExponents
import Definitions.hex_a5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitEdgeClassKummerDlogCongruence
import Theorems.hex_f9.hex_cf.Thm_GlobalTheory_PairTop_extend_to_closure
import Theorems.hex_e4.hex_aa.Thm_GlobalTheory_PairTop_cmul_hahn
import Theorems.hex_83.hex_9b.Thm_GlobalTheory_PairTop_algZp_int
import Theorems.hex_da.hex_dd.Thm_GlobalTheory_PairTop_cong_le
import Theorems.hex_06.hex_24.Thm_GlobalTheory_PairTop_ev_coeff
import Theorems.hex_d5.hex_84.Thm_GlobalTheory_PairTop_value_cong
import Theorems.hex_de.hex_d5.Thm_GlobalTheory_PairTop_exists_xi
import Theorems.hex_be.hex_97.Thm_GlobalTheory_PairTop_coef_bridge
import Theorems.hex_bd.hex_55.Thm_GlobalTheory_PairTop_dl_pres
import Theorems.hex_14.hex_32.Thm_GlobalTheory_PairTop_galois_side
import Theorems.hex_ba.hex_68.Thm_GlobalTheory_PairTop_unit_val
import Theorems.hex_6d.hex_22.Thm_GlobalTheory_PairTop_coefQ_div
import Theorems.hex_00.hex_4b.Thm_GlobalTheory_PairTop_coefQ_supp
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4e.hex_68.Thm_GlobalTheory_EdgeLoc_edge_dlog
import Theorems.hex_cb.hex_a8.Thm_GlobalTheory_EdgeLoc_emb_fix
import Theorems.hex_83.hex_84.Thm_GlobalTheory_EdgeLoc_emb_int
import Theorems.hex_43.hex_81.Thm_GlobalTheory_EdgeLoc_pint
import Theorems.hex_94.hex_b5.Thm_GlobalTheory_EdgeLoc_pow_chain
import Theorems.hex_ff.hex_b7.Thm_GlobalTheory_FN_Sat_alg
import Theorems.hex_36.hex_58.Thm_GlobalTheory_GeoFix_geofix
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_Glue_CuspUp_up
import Theorems.hex_6d.hex_9f.Thm_GlobalTheory_Glue_Cusp_up
import Theorems.hex_7b.hex_e6.Thm_GlobalTheory_Glue_EvRing_ev_ring
import Theorems.hex_19.hex_b4.Thm_GlobalTheory_Glue_IoInh_io_const
import Theorems.hex_b5.hex_5e.Thm_GlobalTheory_Glue_KTExp_mem_KT_iff
import Theorems.hex_de.hex_33.Thm_GlobalTheory_Glue_Prim_mul
import Theorems.hex_5d.hex_47.Thm_GlobalTheory_Glue_SiegLoc_emb_int
import Theorems.hex_66.hex_7f.Thm_GlobalTheory_Glue_exists_cusp_embedding
import Theorems.hex_0f.hex_29.Thm_GlobalTheory_Glue_exists_isReb
import Theorems.hex_2a.hex_2f.Thm_GlobalTheory_Glue_isDl_unique
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_57.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ToricSymbols_coe_conjChar
import Theorems.hex_18.hex_dc.Thm_GlobalTheory_IoEx_castM
import Theorems.hex_d1.hex_cd.Thm_GlobalTheory_IoEx_exists_isIo
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_b5.hex_3c.Thm_GlobalTheory_K5_Basic_cong_gal
import Theorems.hex_8c.hex_2b.Thm_GlobalTheory_K5_Basic_cong_refl
import Theorems.hex_45.hex_ae.Thm_GlobalTheory_K5_Basic_cong_sub
import Theorems.hex_77.hex_d4.Thm_GlobalTheory_K5_Basic_exists_isEmb
import Theorems.hex_75.hex_57.Thm_GlobalTheory_K5_Basic_exists_isKum
import Theorems.hex_ed.hex_51.Thm_GlobalTheory_K5_Basic_isInt_intCast
import Theorems.hex_43.hex_3a.Thm_GlobalTheory_K5_Basic_mem_gn
import Theorems.hex_3a.hex_7d.Thm_GlobalTheory_K5_Basic_zeta_pow_eq_iff
import Theorems.hex_1f.hex_5f.Thm_GlobalTheory_K5_TopGeo_cong_refl
import Theorems.hex_97.hex_4e.Thm_GlobalTheory_K5_TopGeo_cong_sub
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_6a.hex_82.Thm_GlobalTheory_QFam_QAllSubring_mul
import Theorems.hex_6f.hex_87.Thm_GlobalTheory_QFam_QConj_mul
import Theorems.hex_02.hex_07.Thm_GlobalTheory_SiegTwo_Form_mul
import Theorems.hex_4b.hex_67.Thm_GlobalTheory_SiegTwo_IsU_mul
import Theorems.hex_b7.hex_36.Thm_GlobalTheory_Sieg_DlogOne_LD_mul
import Theorems.hex_bf.hex_9d.Thm_GlobalTheory_Sieg_Gal_Cj_mul
import Theorems.hex_46.hex_06.Thm_GlobalTheory_Sieg_Gal_Rel_mul
import Theorems.hex_a9.hex_e9.Thm_GlobalTheory_T_siegel_logCoords_alt
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_51.hex_a4.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_mul
import Theorems.hex_eb.hex_9c.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_mul
import Theorems.hex_65.hex_52.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_mul
import Theorems.hex_0f.hex_9e.Thm_ReciprocityTheory_ChartRestriction_L1_LowUnit_mul
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.ToricSymbols.coe_conjChar
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory.PairTop
namespace GlobalTheory
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ cc : ℕ, ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : GlobalTheory.KZ.Tower Ω ε), (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) →
  ∀ (A : ValuationSubring Ω), ((p : ℕ) : Ω) ∈ A.nonunits →
  ∀ (L n N c d : ℕ) (A₁ a₂ g B₁ b₂ h : ℤ), a₂ ≡ N * g [ZMOD (p : ℤ) ^ L] → b₂ ≡ N * h [ZMOD (p : ℤ) ^ L] → (N : ℤ) ∣ a₂ → (N : ℤ) ∣ b₂ → 1 ≤ n → n ≤ L → 0 < N → Nat.Coprime N p → 1 < c → Nat.Coprime c (6 * N * p) → 1 < d → Nat.Coprime d (6 * N * p) →
    ¬ (((N * p ^ L : ℕ) : ℤ) ∣ A₁) → ¬ (((N * p ^ L : ℕ) : ℤ) ∣ B₁) →
  ∀ (F K Ω' : Type) [Field F] [Field K] [Field Ω'] [Algebra F K] [Algebra F Ω'] [Algebra K Ω'] [IsScalarTower F K Ω'] [IsAlgClosure K Ω'] [Normal F K]
    (e : K →+* X.K), (∀ y, e y ∈ KT X (p ^ L)) →
  ∀ (z a b : K) (ζ α β : Ω'), e z = algebraMap Ω X.K (zt ε p n) → ζ = algebraMap K Ω' z →
    e a = sgN X c N (N * p ^ L) (A₁, a₂) → e b = sgN X d N (N * p ^ L) (B₁, b₂) →
    α ^ (p ^ n) = algebraMap K Ω' a → β ^ (p ^ n) = algebraMap K Ω' b →
  ∀ (x y : (Ω' ≃ₐ[F] Ω') →* Multiplicative (ZMod (p ^ n))), (∀ t, (x t).toAdd = GlobalTheory.NeedB.kum (K := F) (N := p ^ n) ζ α t) → (∀ t, (y t).toAdd = GlobalTheory.NeedB.kum (K := F) (N := p ^ n) ζ β t) →
  ∀ η : (Ω' ≃ₐ[F] Ω') → ZMod (p ^ n), GlobalTheory.KEdge.CobOn (GlobalTheory.K4.geo F K Ω') x y η → IsLocallyConstant (fun t : GlobalTheory.K4.geo F K Ω' => η t) →
  ∃ ξ : ℚ → Ω, (∀ r, ξ r ∈ A) ∧ ∀ s : Ω ≃ₐ[ℚ] Ω, Stab A s → s (zt ε p L) = zt ε p L → (∀ f : F, X.gal s (e (algebraMap F K f)) = e (algebraMap F K f)) →
    ∀ σ : Ω' ≃ₐ[F] Ω', (∀ k k' : K, e k' = X.gal s (e k) → σ (algebraMap K Ω' k) = algebraMap K Ω' k') →
    ∀ (w : K) (φ : HahnSeries ℚ Ω) (t : ZMod (p ^ n)), GlobalTheory.K4.IsTopW ζ x y η σ w → IsDl X A p n ((p : ℚ) ^ L) (e w) φ →
      s (zt ε p (L + n)) = zt ε p n ^ t.val * zt ε p (L + n) →
      ∀ r : ℚ, CgA A p n ((p : Ω) ^ cc * φ.coeff r)
        (s.symm (ξ r) - ξ r - (p : Ω) ^ cc * ((A₁ * h - g * B₁ : ℤ) : Ω) * (t.val : Ω) *
          coefQ (p ^ L) (cmul (smF c 1 (N * p ^ L) (eOm ε (1 / ((N * p ^ L : ℕ) : ℚ))) A₁ a₂) (smF d 1 (N * p ^ L) (eOm ε (1 / ((N * p ^ L : ℕ) : ℚ))) B₁ b₂)) r) := by
  intro p _ hp2
  obtain ⟨c0, hc0⟩ := GlobalTheory.EdgeLoc.edge_dlog p hp2
  refine ⟨c0 + 1, ?_⟩
  intro Ω _ _ _ ε X hj A hpA L n N c d A₁ a₂ g B₁ b₂ h ha₂ hb₂ hNa hNb hn1 hnL hN hNp hc1 hcc hd1 hdc hA₁ hB₁
    F K Ω' _ _ _ _ _ _ _ _ _ e he z a b ζ α β hz hζ ha hb hα hβ x y hx hy η hη hηlc
  have hp : p.Prime := Fact.out
  have hL1 : 1 ≤ L := le_trans hn1 hnL
  have hM : 0 < p ^ L := pow_pos hp.pos L
  obtain ⟨Ωl, _, _, hclo, T, j, hcusp⟩ := exists_cusp_embedding ε X hj p hp2 A hpA
  haveI : IsAlgClosed Ωl := hclo.clo
  haveI : CharZero Ω := algebraRat.charZero Ω
  obtain ⟨ψ, hψ⟩ := exists_isReb p Ωl hclo T L
  obtain ⟨io, hio⟩ := GlobalTheory.IoEx.exists_isIo ε X hj p hp2 A hpA Ωl hclo T j hcusp L ψ hψ
  obtain ⟨ι, hι⟩ := GlobalTheory.K5.Basic.exists_isEmb T L
  obtain ⟨u, αa, βa, za, za', hdla, hua, hEva, hαa, hβa⟩ := GlobalTheory.T.siegel_logCoords_alt ε X hj p hp2 A hpA Ωl hclo T j hcusp L ψ io hL1 hψ hio
    ι hι N c A₁ a₂ g ha₂ hNa hN hNp hc1 hcc hA₁ ⟨e a, he a⟩ ha
  obtain ⟨v, αb, βb, zb, zb', hdlb, hvb, hEvb, hαb, hβb⟩ := GlobalTheory.T.siegel_logCoords_alt ε X hj p hp2 A hpA Ωl hclo T j hcusp L ψ io hL1 hψ hio
    ι hι N d B₁ b₂ h hb₂ hNb hN hNp hd1 hdc hB₁ ⟨e b, he b⟩ hb
  obtain ⟨E, hEK⟩ := extend_to_closure K Ω' Ωl (io.comp (e.codRestrict (KT X (p ^ L)) he))
  replace hEK : ∀ k, E (algebraMap K Ω' k) = io ⟨e k, he k⟩ := hEK
  have hconst := IoInh.io_const hclo hcusp hψ hio
  have hEζ : E ζ = T.ζ n := by
    rw [hζ, hEK, ← hcusp.root, ← hconst]
    exact congrArg io (Subtype.ext hz)
  have hfix : ∀ g' ∈ Ggeo p Ωl ⊓ Gn T L, ∀ k : K, g' (E (algebraMap K Ω' k)) = E (algebraMap K Ω' k) := by
    intro g' hg' k
    rw [hEK]
    refine hio.gal g' 1 ((Basic.mem_gn T L g').1 hg'.2).2 (fun x => hg'.1 _ (hcusp.alg x)) _ _ ?_
    apply (X.exp : X.K →+* HahnSeries ℚ Ω).injective
    ext r
    exact (X.gal_exp 1 _ r).symm
  have hrα : E α ^ (p ^ n) = ι u := by rw [← map_pow, hα, hEK, hua]
  have hrβ : E β ^ (p ^ n) = ι v := by rw [← map_pow, hβ, hEK, hvb]
  have hα0 : E α ≠ 0 := fun h0 => (u.isUnit.map ι).ne_zero (by rw [← hrα, h0, zero_pow (pow_ne_zero _ hp.ne_zero)])
  have hβ0 : E β ≠ 0 := fun h0 => (v.isUnit.map ι).ne_zero (by rw [← hrβ, h0, zero_pow (pow_ne_zero _ hp.ne_zero)])
  obtain ⟨xl, hxl⟩ := Basic.exists_isKum T n (Gn T L) hα0 (fun g' hg' => by rw [hrα]; exact GlobalTheory.EdgeLoc.emb_fix T hι hg' _)
  obtain ⟨yl, hyl⟩ := Basic.exists_isKum T n (Gn T L) hβ0 (fun g' hg' => by rw [hrβ]; exact GlobalTheory.EdgeLoc.emb_fix T hι hg' _)
  have hζ0 : T.ζ (L + n) ≠ 0 := (T.prim _).ne_zero (pow_ne_zero _ hp.ne_zero)
  obtain ⟨lz, hlz⟩ := Basic.exists_isKum T n (Gn T L) hζ0 (fun g' hg' => by
    rw [GlobalTheory.EdgeLoc.pow_chain T.ζ T.ζpow]; exact ((Basic.mem_gn T L g').1 hg').1)
  obtain ⟨ηl, hcoc, hlc, hedge⟩ := galois_side (K := K) T L n E ζ α β hEζ hfix hα0 hβ0 xl yl hxl hyl x y hx hy η hη hηlc
  obtain ⟨o, hoi, hof, hlaw⟩ := hc0 Ωl hclo T L n hnL hn1 ψ hψ ι hι u v αa βa αb βb hdla hdlb _ _ hrα hrβ xl yl lz ηl
    hxl hyl hlz hcoc hlc
  have ip : IsInt p (p : Ωl) := by simpa using GlobalTheory.EdgeLoc.pint (p := p) (Ω := Ωl) 1
  obtain ⟨cξ, xo, xo', hEo, hco⟩ := GlobalTheory.GeoFix.geofix p Ωl hclo T L ψ hψ n ((p : Ωl) * o) (IsIntegral.mul ip hoi)
    (fun g' hg' => by rw [map_mul, map_natCast, hof g' hg'])
  have R := EvRing.ev_ring p Ωl hclo T L ψ hψ
  obtain ⟨Cξ, rfl⟩ := (R.2 _ _ _ hEo).2.2.1
  obtain ⟨ξ, hξA, hξs, hξc⟩ := exists_xi A j n L (hcusp.dense n) Cξ (ev_coeff hEo)
  refine ⟨ξ, hξA, ?_⟩
  intro s hsA hsL hsF σ hσ w φ t hw hφ ht r
  obtain ⟨g0, hg0q, hg0j⟩ := hcusp.up L s hsA
  have hg0 : g0 ∈ Gn T L := (Basic.mem_gn T L g0).2 ⟨by rw [← hcusp.root, hg0j, hsL], hg0q⟩
  obtain ⟨hw0, θ, hθ, hθk⟩ := hw
  have hkum := hedge g0 hg0 (fun f => by
      rw [IsScalarTower.algebraMap_apply F K Ω', hEK]
      exact hio.gal g0 s hg0q hg0j _ _ (hsF f).symm) σ (fun k k' hkk => by
      have hm : X.gal s (e k) ∈ KT X (p ^ L) := by
        rw [KTExp.mem_KT_iff ε X _ hM]
        intro q hq
        rw [X.gal_exp] at hq
        exact (KTExp.mem_KT_iff ε X _ hM _).1 (he k) q (fun h0 => hq (by rw [h0, map_zero]))
      rw [hEK, hEK, hio.gal g0 s hg0q hg0j ⟨e k, he k⟩ ⟨_, hm⟩ rfl] at hkk
      exact hσ k k' (congrArg Subtype.val (io.injective hkk)).symm) w θ hw0 hθ hθk
  obtain ⟨Aw, Bw, κ, S, φ2, hκ, hAK, hBK, hpres, hPA, hPB, hS, hφ2A, hφ2s, hφ2c⟩ :=
    dl_pres ε X hj p A hpA n (p ^ L) (e w) hM ((map_ne_zero e).2 hw0) (he w)
  have sA : GlobalTheory.DlEx.Sp (p ^ L) (X.exp Aw) := (KTExp.mem_KT_iff ε X _ hM _).1 hAK
  have sB : GlobalTheory.DlEx.Sp (p ^ L) (X.exp Bw) := (KTExp.mem_KT_iff ε X _ hM _).1 hBK
  obtain ⟨a', hEa⟩ := hio.ev ⟨Aw, hAK⟩ S (fun q => ⟨hPA.1 q, (hS q).1⟩)
  obtain ⟨b', hEb⟩ := hio.ev ⟨Bw, hBK⟩ S (fun q => ⟨hPB.1 q, (hS q).2⟩)
  obtain ⟨ha0, hai⟩ := unit_val hclo hψ hcusp.int hPA sA hEa
  obtain ⟨hb0, hbi⟩ := unit_val hclo hψ hcusp.int hPB sB hEb
  have hl := hlaw g0 hg0 (E θ) (j κ) _ a' _ b' _ _ hkum ((map_ne_zero j).2 hκ) (hcusp.alg κ) (by
    rw [← map_pow, hθ, hEK, ← hconst, ← map_mul, ← map_mul]
    exact congrArg io (Subtype.ext hpres)) hEa hEb ha0 hai hb0 hbi
  have hlt : lz g0 = t := by
    haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have e1 := hlz g0 hg0
    have e2 : g0 (T.ζ (L + n)) = T.ζ n ^ t.val * T.ζ (L + n) := by
      rw [← hcusp.root, hg0j, ht, map_mul, map_pow, hcusp.root]
    have e3 := mul_right_cancel₀ hζ0 (e1.symm.trans e2)
    rw [Basic.zeta_pow_eq_iff, ← ZMod.natCast_eq_natCast_iff] at e3
    simpa using e3
  rw [hlt, map_sub, map_mul, map_mul] at hl
  obtain ⟨iza, -, ⟨Ca, hCa⟩, -⟩ := R.2 _ _ _ hEva
  obtain ⟨izb, -, ⟨Cb, hCb⟩, -⟩ := R.2 _ _ _ hEvb
  have hval := value_cong hl hco (by simpa only [map_mul, map_natCast] using Basic.cong_gal g0⁻¹ hco)
    (cong_le hnL hαa) (cong_le hnL hβa) (cong_le hnL hαb) (cong_le hnL hβb)
    (GlobalTheory.EdgeLoc.emb_int L ι _) (GlobalTheory.EdgeLoc.emb_int L ι _) iza izb
  have hq' : g0⁻¹ (T.qq L) = T.qq L := ((Basic.mem_gn T L _).1 ((Gn T L).inv_mem hg0)).2
  have hG := (R.2 _ _ _ hEo).2.2.2.2.2 g0⁻¹ hq'
  obtain ⟨CG, hCG⟩ := (R.2 _ _ _ hG).2.2.1
  rw [← hCG] at hG
  rw [← hCa] at hEva
  rw [← hCb] at hEvb
  have hZ0 := (R.1 _ _ _ _ _ _ hEva hEvb).1
  have hZ := (R.2 _ _ _ hZ0).2.2.2.2.1 (((p : ℤ) ^ (c0 + 1) * (A₁ * h - g * B₁) * (t.val : ℤ) : ℤ) : Ωl)
    (Basic.isInt_intCast _) (algZp_int _)
  obtain ⟨CZ, hCZ⟩ := (R.2 _ _ _ hZ).2.2.1
  rw [← hCZ] at hZ
  have hD := (R.1 _ _ _ _ _ _ (R.1 _ _ _ _ _ _ hG hEo).2.2 hZ).2.2
  have hmul := cmul_hahn j _ _ Ca Cb hCa hCb
  generalize cmul (smF c 1 (N * p ^ L) (eOm ε (1 / ((N * p ^ L : ℕ) : ℚ))) A₁ a₂)
    (smF d 1 (N * p ^ L) (eOm ε (1 / ((N * p ^ L : ℕ) : ℚ))) B₁ b₂) = f at hmul ⊢
  have hjf : ∀ m : ℤ, j (coefQ (p ^ L) f ((m : ℚ) / (p : ℚ) ^ L)) = (Ca * Cb).coeff m := fun m => by
    rw [coefQ_div p L hp.pos, hmul]
    split_ifs
    · rfl
    · exact map_zero j
  have hbr := coef_bridge A hpA hclo T j hcusp.int L n (c0 + 1) ψ hψ _ _ φ2 hPA hPB sA sB hφ2s hφ2A hφ2c _ a' _ b' hEa hEb ha0 hb0
    (fun r => s.symm (ξ r) - ξ r - (p : Ω) ^ (c0 + 1) * ((A₁ * h - g * B₁ : ℤ) : Ω) * (t.val : Ω) * coefQ (p ^ L) f r)
    (min Cξ.order 0) (fun q => by
      refine sub_mem (sub_mem ((hsA _).1 (by rw [s.apply_symm_apply]; exact hξA q)) (hξA q))
        (mul_mem (mul_mem (mul_mem (pow_mem (natCast_mem A p) _) (intCast_mem A _)) (natCast_mem A _)) ?_)
      by_cases h0 : coefQ (p ^ L) f q = 0
      · rw [h0]; exact zero_mem A
      · obtain ⟨m, -, rfl⟩ := coefQ_supp p L hp.pos f q h0
        rw [hcusp.int, hjf]
        exact (ev_coeff hZ0 m).1) (fun q hq => by
      by_cases h1 : ξ q = 0
      · obtain ⟨m, hm, e1⟩ := coefQ_supp p L hp.pos f q (fun h0 => hq (by simp [h1, h0]))
        exact ⟨m, (min_le_right _ _).trans hm, e1⟩
      · obtain ⟨m, hm, e1⟩ := hξs q h1
        exact ⟨m, (min_le_left _ _).trans hm, e1⟩) _ _ _ hD (fun m => by
      have e1 : ∀ y, j (s.symm y) = g0⁻¹ (j y) := fun y => by
        conv_rhs => rw [← s.apply_symm_apply y, ← hg0j, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, hCG, hCZ, map_sub, map_sub, e1, map_mul, hjf]
      refine Basic.cong_sub (Basic.cong_sub (Basic.cong_gal _ (hξc m)) (hξc m)) ?_
      simp only [map_mul, map_pow, map_natCast, map_intCast]
      push_cast
      exact Basic.cong_refl _ _) hval r
  have hdl : IsDl X A p n ((p : ℚ) ^ L) (e w) φ2 := by
    rw [← GlobalTheory.IoEx.castM]
    exact ⟨hφ2A, Aw, Bw, κ, hκ, hpres, hPA, hPB, hφ2c⟩
  obtain ⟨z1, hz1, e1⟩ := isDl_unique ε X hj p A hpA n _ _ φ φ2 hφ hdl r
  obtain ⟨z2, hz2, e2⟩ := hbr
  exact ⟨(p : Ω) ^ (c0 + 1) * z1 + z2, add_mem (mul_mem (pow_mem (natCast_mem A p) _) hz1) hz2, by
    linear_combination (p : Ω) ^ (c0 + 1) * e1 + e2⟩
end GlobalTheory

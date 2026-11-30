-- Prove2me | solution 1 for GlobalTheory.PrimePart.typedPartAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:13:36.562556+00:00
-- url     : https://prove2.me/submissions/b6443b69-42b0-47ca-8dbb-f698dce3d6b0

import Mathlib
import Definitions.hex_1c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueEqZeroIffV
import Definitions.hex_14.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeBelowComplexEmbeddingLabelIsMaximalCardStatement
import Definitions.hex_75.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingReducedResidueFieldBijectiveUnramifiedStatement
import Definitions.hex_e6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogarithmicGroupLawSplitByIdempotentStatement
import Definitions.hex_05.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomKerEqIffFrobeniusTwistStatement
import Definitions.hex_23.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegersApproximatingRootOfUnityTwistsStatement
import Definitions.hex_46.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDetPowDepthLeOfIntegralLogHomStatement
import Definitions.hex_4d.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegersActIntegralChartEigenDirectionsStatement
import Definitions.hex_86.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelDirectionsIntegralBasisUnramifiedPrimeStatement
import Definitions.hex_c1.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusActsOnTypeAtValuationStatement
import Definitions.hex_9b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralLogHomDiagonalOfLimitStatement
import Definitions.hex_f2.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupRootsOfUnityTypedLieRanks
import Theorems.hex_2e.hex_f0.Thm_GlobalTheory_PrimePart_cut_diagonal
import Theorems.hex_d7.hex_51.Thm_GlobalTheory_PrimePart_proj_eq
import Theorems.hex_89.hex_2b.Thm_GlobalTheory_PrimePart_diagonal_mulVec
import Theorems.hex_59.hex_d5.Thm_GlobalTheory_PrimePart_coord_mulVec
import Theorems.hex_2a.hex_bd.Thm_GlobalTheory_PrimePart_intSpan_equiv
import Theorems.hex_ff.hex_9a.Thm_GlobalTheory_PrimePart_nonempty_muAction
import Theorems.hex_f6.hex_5f.Thm_GlobalTheory_PrimePart_exists_orbit
import Theorems.hex_a6.hex_c6.Thm_GlobalTheory_PrimePart_exists_hom_of_approx
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_94.hex_7d.Thm_GlobalTheory_FormalInv_substAlgEquiv_apply
import Theorems.hex_e5.hex_53.Thm_GlobalTheory_FormalInv_substAlgEquiv_symm_apply
import Theorems.hex_71.hex_05.Thm_GlobalTheory_FormalInv_sumFamily_inl
import Theorems.hex_49.hex_3c.Thm_GlobalTheory_FormalInv_sumFamily_inr
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_8f.hex_b6.Thm_GlobalTheory_PrimePart_isIntHom_comp
import Theorems.hex_6f.hex_45.Thm_GlobalTheory_T_exists_integers_approximating_root_of_unity_twists
import Theorems.hex_9b.hex_64.Thm_GlobalTheory_T_formalGroupDetPowDepth_le_of_integralLogHom
import Theorems.hex_27.hex_98.Thm_GlobalTheory_T_label_directions_integral_basis_unramified_prime
import Theorems.hex_c3.hex_f2.Thm_GlobalTheory_T_logarithmic_group_law_split_by_idempotent
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_apply
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_symm_apply
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inl
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inr
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PrimePart
open NumberField MvPowerSeries IsLocalRing
open ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {T : CDVR} {io : c.F →+* T.Fr} {p : ℕ} [Fact p.Prime]
variable [StarRing (𝓞 E)] {y : IntFr Xo c T io} (Ch : IntegralChartA3 Xo c T io y) (X : ValExt T p)
namespace GlobalTheory.PrimePart
theorem _root_.solution (hp : UnramIn E p) (τ : E →+* ℂ) : TypedPartAt Ch X τ := by
  classical
  obtain ⟨h, h0, hc, lab, horb, hpow, hroot⟩ := exists_orbit (io := io) X hp τ
  haveI : NeZero h := ⟨h0.ne'⟩
  obtain ⟨L, hL, hLU, hUL⟩ := GlobalTheory.T.label_directions_integral_basis_unramified_prime E H Dw l Xo c p T io X y Ch hp
  set U : Matrix (Fin (chD Ch.ch)) (Lt1 Dw) X.C := Matrix.of fun e ℓ => lieVec Ch X ℓ e with hU
  obtain ⟨-, -, hinj, hker⟩ := id horb

  let t : X.C → (E →+* ℂ) → X.C := fun z => Function.extend lab (fun s => z ^ p ^ s.val) 0
  have ht1 : ∀ z s, t z (lab s) = z ^ p ^ s.val := fun z s => hinj.extend_apply _ _ s
  have ht0 : ∀ z σ, (¬ ∃ s, lab s = σ) → t z σ = 0 := fun z σ hσ => Function.extend_apply' _ _ σ hσ
  have happ : ∀ z : X.C, z ^ (p ^ h - 1) = 1 → ∀ r : ℝ, ∃ a : 𝓞 E, ∀ σ,
      (r : WithTop ℝ) ≤ vX_vp X (embX io X σ a - t z σ) := by
    intro z hz r
    obtain ⟨a, h1, h2⟩ := GlobalTheory.T.exists_integers_approximating_root_of_unity_twists E H l c p T io X τ h h0 lab hpow z hz (hroot z hz) r
    refine ⟨a, fun σ => ?_⟩
    by_cases hσ : ∃ s, lab s = σ
    · obtain ⟨s, rfl⟩ := hσ
      rw [ht1]; exact h1 s
    · rw [ht0 z σ hσ, sub_zero]; exact h2 σ fun e => hσ ((hker σ).1 e)

  let K := Σ s : ZMod h, Fin (Dw.mult (lab s))
  let e : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm
  let j₀ : K → Lt1 Dw := fun k => ⟨lab k.1, k.2⟩
  have hj₀ : Function.Injective j₀ := by
    rintro ⟨s, k⟩ ⟨s', k'⟩ hk
    obtain rfl : s = s' := hinj (congrArg Sigma.fst hk)
    obtain rfl : k = k' := eq_of_heq (Sigma.mk.inj hk).2
    rfl
  let j : Fin (Fintype.card K) → Lt1 Dw := fun b => j₀ (e b)
  have hj : Function.Injective j := hj₀.comp e.injective
  have hjr : ∀ ℓ : Lt1 Dw, (∃ s, lab s = ℓ.1) → ∃ b, j b = ℓ := by
    rintro ⟨σ, k⟩ ⟨s, rfl⟩
    exact ⟨e.symm ⟨s, k⟩, congrArg j₀ (e.apply_symm_apply _)⟩
  have hIP : U.submatrix id j * L.submatrix j id = U * Matrix.diagonal (fun ℓ : Lt1 Dw => t 1 ℓ.1) * L :=
    proj_eq hj _ (fun b => by rw [show (j b).1 = lab (e b).1 from rfl, ht1, one_pow])
      fun ℓ hℓ => ht0 1 _ fun hs => hℓ (hjr ℓ hs)
  have hPI : L.submatrix j id * U.submatrix id j = 1 := by
    have := cut_diagonal hLU hj (fun _ => 1)
    rwa [Matrix.diagonal_one, Matrix.mul_one, hUL, Matrix.mul_one, Matrix.diagonal_one] at this
  have hco : (1 : Matrix _ _ X.C) - U.submatrix id j * L.submatrix j id =
      U * Matrix.diagonal (fun ℓ : Lt1 Dw => 1 - t 1 ℓ.1) * L := by
    rw [hIP, ← Matrix.diagonal_sub, Matrix.diagonal_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUL]
  obtain ⟨G', ⟨ι', hι⟩, ⟨π', hπ⟩⟩ := GlobalTheory.T.logarithmic_group_law_split_by_idempotent X.C (vX_vp X) _ _ (fgl Ch X) (U.submatrix id j) (L.submatrix j id)
    (fun a b => isIntV_jX X _) (fun a b => hL _ _) hPI
    (by rw [hIP]; exact exists_hom_of_approx Ch X hL hUL (t 1) (happ 1 (one_pow _)))
    (by
      rw [hco]
      refine exists_hom_of_approx Ch X hL hUL (fun σ => 1 - t 1 σ) fun r => ?_
      obtain ⟨a, ha⟩ := happ 1 (one_pow _) r
      refine ⟨1 - a, fun σ => ?_⟩
      rw [map_sub (embX io X σ), map_one, sub_sub_sub_cancel_left, AddValuation.map_sub_swap]
      exact ha σ)
  have hfix : ∀ ℓ : Lt1 Dw, (U.submatrix id j * L.submatrix j id).mulVec (lieVec Ch X ℓ) =
      t 1 ℓ.1 • lieVec Ch X ℓ := fun ℓ => by
    rw [hIP]; exact diagonal_mulVec hLU _ ℓ
  have hco' : ∀ (ℓ : Lt1 Dw) b, (L.submatrix j id).mulVec (lieVec Ch X ℓ) b = if j b = ℓ then 1 else 0 :=
    fun ℓ b => coord_mulVec hLU j ℓ b
  let q : ∀ s, {b : Fin (Fintype.card K) // (e b).1 = s} ≃ Fin (Dw.mult (lab s)) := fun s =>
    (e.subtypeEquiv (q := fun k : K => k.1 = s) fun _ => Iff.rfl).trans (Equiv.sigmaSubtype s)
  have hq : ∀ s b, j b.1 = ⟨lab s, q s b⟩ := by
    rintro s ⟨b, rfl⟩; rfl
  refine ⟨h, h0, hc, lab, horb, _, G', fun b => (e b).1, U.submatrix id j, L.submatrix j id,
    ⟨⟨ι', hι⟩, ⟨π', hπ⟩, hPI, fun ℓ => ⟨fun hℓ => ?_, fun hℓ => ?_⟩⟩, nonempty_muAction _ _ _ _ fun z hz => ?_,
    fun s => ?_, fun s => ?_, fun s f hf => ⟨⟨fun a b => ?_, ?_⟩, fun a b hb => ?_, fun k => le_antisymm ?_ ?_⟩⟩
  · obtain ⟨s, hs⟩ := (hker _).1 hℓ
    rw [hfix, ← hs, ht1, one_pow, one_smul]
  · rw [hfix, ht0 1 _ fun hs => hℓ ((hker _).2 hs), zero_smul]
  · obtain ⟨φ, hφ⟩ := exists_hom_of_approx Ch X hL hUL (t z) (happ z hz)
    have := isIntHom_comp hι (isIntHom_comp hφ hπ)
    rw [cut_diagonal hLU hj] at this
    exact ⟨_, by simpa only [show ∀ b, (j b).1 = lab (e b).1 from fun _ => rfl, ht1] using this⟩
  · rw [← intSpan_equiv (q s)]
    congr 1
    funext b
    rw [← hq]; rfl
  · rw [Fintype.card_congr (q s), Fintype.card_fin, Dw.rank, Nat.add_sub_cancel]
    unfold Datum.mult InPsi
    congr
  · beta_reduce; rw [frame, hco']; unfold IsIntV; split_ifs <;> simp
  · choose r hr using fun a : Fin (rk f) => hjr ⟨f.1, Fin.castLE (rk_le f) a⟩ ⟨s, hf.symm⟩
    refine ⟨r, ?_⟩
    have : (Matrix.of fun a b => (L.submatrix j id).mulVec (frame Ch X f a) (r b)) = 1 := by
      ext a b
      rw [Matrix.of_apply, frame, hco', hr, Matrix.one_apply]
      simp [eq_comm]
    rw [this]; simp
  · rw [frame, hco', if_neg]
    intro hb'
    exact hb (hinj ((congrArg Sigma.fst hb').trans hf))
  · exact GlobalTheory.T.formalGroupDetPowDepth_le_of_integralLogHom X.C _ _ _ _ k _ _ _ _ hπ _
  · have := GlobalTheory.T.formalGroupDetPowDepth_le_of_integralLogHom X.C _ _ _ _ k _ _ _ _ hι fun a => (L.submatrix j id).mulVec (frame Ch X f a)
    simp only [Matrix.mulVec_mulVec, frame, hfix, hf, ht1, one_pow, one_smul] at this
    exact this
end GlobalTheory.PrimePart

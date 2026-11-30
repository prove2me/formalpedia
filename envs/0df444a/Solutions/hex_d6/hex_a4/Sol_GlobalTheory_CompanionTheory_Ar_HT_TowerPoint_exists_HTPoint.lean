-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.TowerPoint.exists_HTPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:49:20.547472+00:00
-- url     : https://prove2.me/submissions/c8cf35cc-3351-4ebe-9e14-82788b24bcbd

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_9c.hex_55.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CompleteIntegersPropertiesStatement
import Definitions.hex_76.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PolarisedLatticeTowerExistsStatement
import Definitions.hex_00.hex_87.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DivisibleGroupFromTowerStatement
import Definitions.hex_34.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DivisibleGroupTowerCompatibilityStatement
import Definitions.hex_ea.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DivisibleGroupTowerDualStatement
import Definitions.hex_31.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DivisibleGroupTowerFreeStatement
import Definitions.hex_64.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TateMapDualHomBidual
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_67.hex_f7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisRest
import Definitions.hex_30.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PolarisedDivisibleGroupExists
import Theorems.hex_51.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_HT_TowerPoint_exists_point
import Theorems.hex_bd.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_HT_TowerPoint_baseChange_alt
import Theorems.hex_d4.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_HT_TowerPoint_baseChange_perfect
import Theorems.hex_ef.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_HT_TowerPoint_span_gen
import Theorems.hex_c9.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_HT_TowerPoint_span_gen_baseChange
import Theorems.hex_bc.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_HT_TowerPoint_exists_inc
import Theorems.hex_28.hex_8f.Thm_GlobalTheory_CompanionTheory_Ar_HT_TowerPoint_lev_surjective
import Theorems.hex_58.hex_6f.Thm_GlobalTheory_CompanionTheory_Ar_HT_TowerPoint_lam_tau_act
import Theorems.hex_79.hex_6a.Thm_GlobalTheory_CompanionTheory_Ar_HT_TowerPoint_pairing_tau
import Theorems.hex_5a.hex_3e.Thm_GlobalTheory_CompanionTheory_Ar_HT_TowerPoint_tateMap_bijective
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_71.hex_8f.Thm_GlobalTheory_CompanionTheory_Ar_HT_dlog_lagrangian
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_b9.hex_dd.Thm_GlobalTheory_PDivGroup_dlog_tateMap
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_44.hex_62.Thm_GlobalTheory_PDivGroup_tate_free_perfect
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_d0.hex_0f.Thm_GlobalTheory_T_complete_integers_properties
import Theorems.hex_e0.hex_3a.Thm_GlobalTheory_T_divisible_group_from_tower
import Theorems.hex_a0.hex_44.Thm_GlobalTheory_T_divisible_group_tower_compatibility
import Theorems.hex_17.hex_58.Thm_GlobalTheory_T_divisible_group_tower_dual
import Theorems.hex_a4.hex_b1.Thm_GlobalTheory_T_divisible_group_tower_free
import Theorems.hex_60.hex_d9.Thm_GlobalTheory_T_polarised_lattice_tower_exists
import Theorems.hex_0f.hex_77.Thm_GlobalTheory_finitePartMap_id
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
import Theorems.hex_2e.hex_6b.Thm_P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
import Theorems.hex_bf.hex_ca.Thm_PositivityTheory_HtPt_Twpdiv_Ord_finrank_eq
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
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
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply
attribute [local simp] GlobalTheory.finitePartMap_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj
attribute [local simp] P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt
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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.TowerPoint
namespace GlobalTheory.CompanionTheory.Ar.HT.TowerPoint
theorem _root_.solution : FarguesHodgeTate → ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [IsDomain O] [Algebra O C] (hv : v.Integers O) (hp : v (p : C) < 1) (hO : IsAdicComplete (Ideal.span {(p : O)}) O) (E : Type) [Field E] [NumberField E] (c : E ≃+* E) (hc : ∀ x, c (c x) = x) (La : Type) [AddCommGroup La] [Module (𝓞 E) La] (EF : La →ₗ[ℤ] La →ₗ[ℤ] ℤ) (N : ℕ) (u : Fin N → La) (hu : IsPolLattice c p EF u) (L : Type) [AddCommGroup L] [Module O L] [Module.Free O L] [Module.Finite O L] (X : OrdTower p O La L) (ρL : 𝓞 E →+* Module.End O L) (ζ : ℕ → Oˣ) (κ : O), (∀ a : 𝓞 E, X.Acts (DistribMulAction.toAddMonoidHom La a) (ρL a)) → 2 * Module.finrank O L = Module.finrank ℤ La → (∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) → (∀ n, ζ (n + 1) ^ p = ζ n) → X.PairingExtends EF ζ → IsHTConst v p κ → ∃ P : HTPoint C O c κ N (C ⊗[ℤ] La) (C ⊗[O] Module.Dual O L), IsPointOf p X.der EF ζ ρL u P := by
  intro hF p _ C _ _ _ v O _ _ _ hv hp hO E _ _ c hc La _ _ EF N u hu L _ _ _ _ X ρL ζ κ hact hrank hprim hcomp
    hpair hκ
  classical
  haveI := hu.free
  haveI := hu.finite
  haveI : IsFractionRing O C := hv.isFractionRing
  haveI : IsIntegrallyClosed O := hv.isIntegrallyClosed
  obtain ⟨alg⟩ := (GlobalTheory.T.complete_integers_properties p C v O hv hp hO).1
  letI := alg
  obtain ⟨ρ, T, e, h1, h2, h3, h4, h5, h6, h7, h8⟩ := GlobalTheory.T.polarised_lattice_tower_exists p C v O hv hp hO E c La EF N u hu
  obtain ⟨G, ee, τ, hre, hheight, j, hj⟩ := GlobalTheory.T.divisible_group_from_tower p C v O hv hp hO La L X
  obtain ⟨lam, hlam⟩ := GlobalTheory.T.divisible_group_tower_dual p C v O hv hp hO La L X G ee τ hre EF ζ hprim hcomp hpair
  obtain ⟨jj, hder, hjj⟩ := GlobalTheory.T.divisible_group_tower_free p C v O hv hp hO La L X G ee τ hre
  have hend := (GlobalTheory.T.divisible_group_tower_compatibility p C v O hv hp hO La L X G ee τ hre).1
  haveI : Module.Free O G.omega := Module.Free.of_equiv jj.symm
  haveI : Module.Finite O G.omega := Module.Finite.equiv jj.symm

  let ζ' : ℕ → O := fun n => ((ζ n : Oˣ) : O)
  have hprim' : ∀ n, IsPrimitiveRoot (ζ' n) (p ^ n) := fun n => (IsPrimitiveRoot.coe_units_iff).2 (hprim n)
  have h0 : ζ' 0 = 1 := by simpa using (hprim' 0).pow_eq_one
  have hs : ∀ n, ζ' (n + 1) ^ p = ζ' n := fun n => by
    change ((ζ (n + 1) : Oˣ) : O) ^ p = (ζ n : O)
    rw [← Units.val_pow_eq_pow_val, hcomp]
  have hζ1 : ζ' 1 ≠ 1 := by
    have := (hprim' 1).ne_one (by simpa using (Fact.out : p.Prime).one_lt)
    exact this

  let b0 : LinearMap.BilinForm ℤ_[p] (ℤ_[p] ⊗[ℤ] La) := LinearMap.BilinForm.baseChange ℤ_[p] EF
  let Bp : LinearMap.BilinForm ℤ_[p] G.Tate :=
    b0.compl₁₂ j.symm.toLinearMap j.symm.toLinearMap
  have hjs : ∀ a, j.symm (τ a) = 1 ⊗ₜ a := fun a => by rw [← hj, LinearEquiv.symm_apply_apply]
  have hBp : ∀ a b, Bp (τ a) (τ b) = ((EF a b : ℤ) : ℤ_[p]) := fun a b => by
    simp [Bp, b0, hjs, LinearMap.BilinForm.baseChange_tmul]
  have hBpalt : ∀ x, Bp x x = 0 := fun x => baseChange_alt EF hu.alt _
  have hBpbij : Function.Bijective Bp := by
    have hb := baseChange_perfect (R := ℤ_[p]) EF hu.alt hu.unimod
    constructor
    · intro x y hxy
      refine j.symm.injective (hb.1 (LinearMap.ext fun w => ?_))
      have := LinearMap.congr_fun hxy (j w)
      simpa [Bp] using this
    · intro f
      obtain ⟨w, hw⟩ := hb.2 (f ∘ₗ j.toLinearMap)
      refine ⟨j w, LinearMap.ext fun y => ?_⟩
      have := LinearMap.congr_fun hw (j.symm y)
      simpa [Bp, b0] using this
  have hpairing : ∀ x y, pairing G O y (tateMap G G.dual O lam x) = Bp x y • muTate O ζ' h0 hs := by
    have hst : Submodule.span ℤ_[p] (Set.range τ) = ⊤ := by
      have := span_gen j
      simpa only [hj] using this
    have hbil : (pairing G O).flip ∘ₗ tateMap G G.dual O lam =
        Bp.compr₂ (LinearMap.toSpanSingleton ℤ_[p] _ (muTate O ζ' h0 hs)) := by
      refine LinearMap.ext_on hst ?_
      rintro _ ⟨a, rfl⟩
      refine LinearMap.ext_on hst ?_
      rintro _ ⟨b, rfl⟩
      change pairing G O (τ b) (tateMap G G.dual O lam (τ a)) = Bp (τ a) (τ b) • muTate O ζ' h0 hs
      rw [hBp]
      exact pairing_tau hre hlam h0 hs a b
    intro x y
    exact LinearMap.congr_fun (LinearMap.congr_fun hbil x) y
  have hperf := PDivGroup.tate_free_perfect p O C G
  have hbij : Function.Bijective (tateMap G G.dual O lam) :=
    tateMap_bijective lam (muTate O ζ' h0 hs) (hperf.2.2.2.2.2.1 ζ' h0 hs hprim') hperf.2.2.2.2.2.2.2 Bp hBpbij
      hpairing
  have hrk : 2 * Module.finrank O G.omega = G.height := by
    rw [jj.finrank_eq, ← (Module.Free.chooseBasis O L).toDualEquiv.finrank_eq, hrank, hheight]

  let B : LinearMap.BilinForm O (O ⊗[ℤ_[p]] G.Tate) := LinearMap.BilinForm.baseChange O Bp
  have hBB : ∀ x y, B (1 ⊗ₜ x) (1 ⊗ₜ y) = algebraMap ℤ_[p] O (Bp x y) := fun x y => by
    simp [B, LinearMap.BilinForm.baseChange_tmul, Algebra.algebraMap_eq_smul_one]
  obtain ⟨hcok, hlag⟩ := GlobalTheory.CompanionTheory.Ar.HT.dlog_lagrangian hF p C v O hv hp hO G lam ζ' h0 hs B κ hζ1 hκ hbij hrk
    (fun x y => ⟨Bp x y, hpairing x y, hBB x y⟩) (baseChange_alt Bp hBpalt)
  let D : O ⊗[ℤ_[p]] G.Tate →ₗ[O] Module.Dual O L :=
    jj.toLinearMap ∘ₗ dlogLinear G ∘ₗ (tateMap G G.dual O lam).baseChange O
  let gen : La →+ O ⊗[ℤ_[p]] G.Tate := ((TensorProduct.mk ℤ_[p] O G.Tate 1).toAddMonoidHom).comp τ
  have hDgen : ∀ x, D (gen x) = jj (dlog G (tateMap G G.dual O lam (τ x))) := fun x => by
    simp [D, gen]
  obtain ⟨inc, hinc⟩ := exists_inc (C := C) (O := O) j
  have hinc' : ∀ a, inc (gen a) = 1 ⊗ₜ a := fun a => by
    have := hinc a
    rwa [hj] at this
  have hgen : Submodule.span O (Set.range gen) = ⊤ := by
    have h' := span_gen_baseChange (O := O) j
    simp only [hj] at h'
    exact h'
  have hlin : ∀ (a : 𝓞 E) x, D (gen (a • x)) = D (gen x) ∘ₗ ρL (RingOfIntegers.mapRingEquiv c a) := by
    intro a x
    obtain ⟨f, -, hf⟩ := hend _ _ (hact (RingOfIntegers.mapRingEquiv c a))
    have h := lam_tau_act (ψ := fun y => a • y) hlam hf (fun y z => hu.adj a y z) x
    rw [hDgen, hDgen, h, dlog_tateMap, hjj _ _ f (hact _) hf]
  obtain ⟨P, hPρ, hPe, hPt, hPom, hPΩ, hPht⟩ := exists_point (κ := κ) (u := u) ρL ρ T e h1 h2 h3 h4 h5 h6 h7 h8 inc gen
    hinc' hgen D B (fun a b => by
      change B (1 ⊗ₜ τ a) (1 ⊗ₜ τ b) = _
      rw [hBB, hBp, map_intCast]) hlin
    (fun w => by
      obtain ⟨m, hm⟩ := hcok (jj.symm w)
      refine ⟨m, ?_⟩
      change jj (_) = _
      rw [hm, map_smul, LinearEquiv.apply_symm_apply]) hκ.1
    (fun x => by
      have hz : ∀ y, D y = 0 ↔ (dlogLinear G ∘ₗ (tateMap G G.dual O lam).baseChange O) y = 0 := fun y =>
        jj.map_eq_zero_iff
      simp only [hz]
      exact hlag x)
  refine ⟨P, hPt, fun a x => by rw [hPρ]; exact h1 a x, fun x y => by rw [hPe]; exact h4 x y, hPom,
    fun a w => by rw [hPΩ]; rfl, ?_⟩
  intro n x f w hf hd
  have hfe : f = (ee n (charElem (tateMap G G.dual O lam (τ x)) n)).1 := funext fun t => by
    obtain ⟨b, rfl⟩ := lev_surjective n t
    rw [hf, hlam]
  have h9 := hder (tateMap G G.dual O lam (τ x)) n
  rw [← hfe] at h9
  obtain ⟨y, hy⟩ := (X.der_unique n f w _ hd).1 h9
  refine ⟨1 ⊗ₜ y, by rw [hPom]; exact ⟨y, rfl⟩, ?_⟩
  rw [hPht, hDgen, hy, TensorProduct.tmul_add, TensorProduct.tmul_smul]
end GlobalTheory.CompanionTheory.Ar.HT.TowerPoint

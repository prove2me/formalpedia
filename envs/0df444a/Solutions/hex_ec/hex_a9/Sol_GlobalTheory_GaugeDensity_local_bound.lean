-- Prove2me | solution 1 for GlobalTheory.GaugeDensity.local_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:28:51.68814+00:00
-- url     : https://prove2.me/submissions/4fbc45d1-2c28-42bd-882c-bd401016376c

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_1c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardQuadricSubSqLe
import Definitions.hex_4b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreFamilyHermitianQuadraticFormAtUnitProps
import Definitions.hex_28.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarModulusTensorEqModulusNorm
import Definitions.hex_ad.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNiceLocalFieldProductRingInfiniteAdelesComplet
import Definitions.hex_34.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreMeasuresTransportUnitarySimilitude
import Definitions.hex_ee.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianQuadraticUnitaryLocalComponents
import Definitions.hex_72.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarModulusProductFormulaTotallyReal
import Definitions.hex_85.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsResidueEqZeroIff
import Definitions.hex_b4.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFieldIffNoResidualRoot
import Definitions.hex_ce.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsSupersetMemSUnits
import Definitions.hex_5d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyLocalDensityStandardLatticeBound
import Theorems.hex_4f.hex_82.Thm_GlobalTheory_GaugeDensity_gram_symm
import Theorems.hex_6c.hex_e6.Thm_GlobalTheory_GaugeDensity_latV_eq
import Theorems.hex_d1.hex_b2.Thm_GlobalTheory_GaugeDensity_q_coord
import Theorems.hex_86.hex_3f.Thm_GlobalTheory_GaugeDensity_residue_eq_iff
import Theorems.hex_a9.hex_a4.Thm_GlobalTheory_GaugeDensity_vol_class
import Theorems.hex_a9.hex_80.Thm_GlobalTheory_GaugeDensity_vol_fibre
import Theorems.hex_ce.hex_93.Thm_GlobalTheory_GaugeDensity_tupMeas_latV
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c7.hex_00.Thm_GlobalTheory_GaugeProdFormula_card_residue
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_ba.hex_3c.Thm_GlobalTheory_QuadricCount_card_quadric_sub_sq_le
import Theorems.hex_69.hex_80.Thm_GlobalTheory_ResidueBoxVolume_measureReal_residueBox
import Theorems.hex_90.hex_37.Thm_GlobalTheory_SelfDualGenus_finite_residueField_adicCompletionIntegers
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.GaugeDensity
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {d M : ℕ} (b : Module.Basis (Fin d) F E) (J : Matrix (Fin M) (Fin M) E)
  (v : HeightOneSpectrum (𝓞 F))
namespace GlobalTheory.GaugeDensity
theorem _root_.solution (hσ : IsCMExt F E σ) (hJ : IsHermND σ J) (hM : 1 ≤ M)
    (h2 : Valued.v (2 : Fv F v) = 1)
    (hS : ∀ p q, algebraMap F (Fv F v) (gram σ b J p q) ∈ v.adicCompletionIntegers F)
    (hdet : Valued.v (algebraMap F (Fv F v) (gram σ b J).det) = 1)
    (lam : Measure (Fv F v ⊗[F] E)) (ν : Measure (Fv F v)) (hl : lam.IsAddHaarMeasure)
    (hν : ν.IsAddHaarMeasure) (hl1 : lam (intV b v) = 1)
    (hν1 : ν (v.adicCompletionIntegers F : Set (Fv F v)) = 1) (β : Fv F v) (hβ : Valued.v β = 1)
    (m : Measure (Fin 1 → Fin M → Fv F v ⊗[F] E))
    (hm : FibAt (Fv F v) σ J (tupMeas lam 1 M) ν β m) :
    |(m (latV b v)).toReal - 1| * (Ideal.absNorm v.asIdeal : ℝ) ^ M ≤
      (Ideal.absNorm v.asIdeal : ℝ) := by
  classical
  haveI := GlobalTheory.SelfDualGenus.finite_residueField_adicCompletionIntegers v
  letI := Fintype.ofFinite (IsLocalRing.ResidueField (v.adicCompletionIntegers F))
  have hd : d = 2 := by rw [← hσ.2.2.1, Module.finrank_eq_card_basis b, Fintype.card_fin]
  subst hd
  haveI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  haveI : (tupMeas lam 1 M).IsAddHaarMeasure := by
    haveI : (Measure.pi fun _ : Fin M => lam).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
    exact Measure.pi.isAddHaarMeasure _
  let O := v.adicCompletionIntegers F
  let ρ := IsLocalRing.residue O
  let S₀ : Matrix (Fin M × Fin 2) (Fin M × Fin 2) O := Matrix.of fun p q => ⟨_, hS p q⟩
  let β₀ : O := ⟨β, hβ.le⟩
  have hS₀ : S₀.map O.subtype = (gram σ b J).map (algebraMap F (Fv F v)) := rfl
  have hunit : ∀ x : O, Valued.v (x : Fv F v) = 1 → ρ x ≠ 0 := fun x hx =>
    ((HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.2 hx).map ρ).ne_zero
  have hcount := GlobalTheory.QuadricCount.card_quadric_sub_sq_le _ _ (S₀.map ρ) (ρ β₀)
    (by have := hunit 2 h2; rwa [map_ofNat] at this)
    (by
      ext p q
      simp only [Matrix.transpose_apply, Matrix.map_apply]
      congr 1
      exact Subtype.ext (congrArg (algebraMap F (Fv F v)) ((gram_symm σ b J hσ hJ).apply p q)))
    (by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      refine hunit _ ?_
      rw [← hdet, RingHom.map_det, RingHom.mapMatrix_apply, ← hS₀, ← RingHom.mapMatrix_apply,
        ← RingHom.map_det]
      rfl)
  have hbox := GlobalTheory.ResidueBoxVolume.measureReal_residueBox F v _ (tupMeas lam 1 M) _ (coord b v)
    {x | x ⬝ᵥ (S₀.map ρ) *ᵥ x = ρ β₀}
  have key : ∀ (X : Fin 1 → Fin M → Fv F v ⊗[F] E) (y : Fin M × Fin 2 → O),
      (∀ i, coord b v X i = (y i : Fv F v)) →
      ((fun i => ρ (y i)) ⬝ᵥ (S₀.map ρ) *ᵥ (fun i => ρ (y i)) = ρ β₀ ↔
        Valued.v (qR (Fv F v) σ J (X 0) - β) < 1) := by
    intro X y hy
    have e1 : (fun i => ρ (y i)) ⬝ᵥ (S₀.map ρ) *ᵥ (fun i => ρ (y i)) = ρ (y ⬝ᵥ S₀ *ᵥ y) := by
      simp [dotProduct, Matrix.mulVec]
    have e2 : qR (Fv F v) σ J (X 0) = O.subtype (y ⬝ᵥ S₀ *ᵥ y) := by
      rw [q_coord σ b, ← hS₀]
      simp only [dotProduct, Matrix.mulVec, map_sum, map_mul, hy, Matrix.map_apply]
      rfl
    rw [e1, e2, residue_eq_iff]
    rfl
  have hset : {X | ∃ y : Fin M × Fin 2 → O, (∀ i, coord b v X i = (y i : Fv F v)) ∧
      (fun i => ρ (y i)) ∈ {x | x ⬝ᵥ (S₀.map ρ) *ᵥ x = ρ β₀}} =
      latV b v ∩ (fun X => qR (Fv F v) σ J (X 0)) ⁻¹' {c | Valued.v (c - β) < 1} := by
    rw [latV_eq]
    ext X
    constructor
    · rintro ⟨y, h1, h3⟩
      exact ⟨fun i => h1 i ▸ (y i).2, (key X y h1).1 h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨fun i => ⟨_, h1 i⟩, fun _ => rfl, (key X (fun i => ⟨_, h1 i⟩) fun _ => rfl).2 h3⟩
  rw [hset, ← latV_eq, measureReal_def, measureReal_def, tupMeas_latV b v lam hl1,
    vol_fibre σ b J v hσ h2 lam ν hl hν β hβ m hm, ENNReal.toReal_mul, ENNReal.toReal_one, mul_one,
    GlobalTheory.GaugeProdFormula.card_residue, Set.ncard_eq_toFinset_card', Set.toFinset_setOf] at hbox
  have hv := vol_class v ν hν1 β₀
  rw [← Nat.card_eq_fintype_card, GlobalTheory.GaugeProdFormula.card_residue, ← hbox] at hcount
  have hq : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  have hcard : Fintype.card (Fin (n + 1) × Fin 2) = 2 * n + 1 + 1 := by simp; ring
  rw [hcard, Nat.add_sub_cancel] at hcount
  change (ν {c | Valued.v (c - β) < 1}).toReal * _ = 1 at hv
  generalize (ν {c | Valued.v (c - β) < 1}).toReal = t at hv hcount
  generalize (m (latV b v)).toReal = a at hcount ⊢
  generalize (Ideal.absNorm v.asIdeal : ℝ) = q at hq hv hcount ⊢
  have e : (a * t * q ^ (2 * n + 1 + 1) - q ^ (2 * n + 1)) ^ 2 =
      (|a - 1| * q ^ (n + 1)) ^ 2 * q ^ (2 * n) := by
    rw [mul_pow, sq_abs]
    have : a * t * q ^ (2 * n + 1 + 1) = a * q ^ (2 * n + 1) := by
      rw [pow_succ q (2 * n + 1)]; linear_combination a * q ^ (2 * n + 1) * hv
    rw [this]
    ring
  rw [e, show q ^ (2 * n + 1 + 1) = q ^ 2 * q ^ (2 * n) by ring] at hcount
  exact (pow_le_pow_iff_left₀ (by positivity) hq.le two_ne_zero).1
    (le_of_mul_le_mul_right hcount (by positivity))
end GlobalTheory.GaugeDensity

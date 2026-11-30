-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.exists_logPeriods_range_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:04:40.183181+00:00
-- url     : https://prove2.me/submissions/bd78b5f5-43bd-4352-97d7-4c8ee280f08f

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_55.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsAbLift
import Definitions.hex_8e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PosSemidefOfIntQuadNonneg
import Definitions.hex_d2.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PLogCoverDescent
import Definitions.hex_45.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionTensorPullbackRingHomBijective
import Definitions.hex_30.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsConstAddEquivOfRangeEq
import Definitions.hex_2b.hex_50.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicGroupLawGermStatement
import Definitions.hex_06.hex_97.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SaturatedLatticeQuotientCountStatement
import Definitions.hex_26.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodLatticeOnPuncturedDisc
import Theorems.hex_40.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_Flat_QuotLoc_expCover_mem_punctured
import Theorems.hex_9c.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_QuotLoc_exists_mem_logCover
import Theorems.hex_b7.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_QuotLoc_differentiable_expCover
import Theorems.hex_45.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_QuotLoc_expCover_add_single
import Theorems.hex_18.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_QuotLoc_add_single_mem_logCover
import Theorems.hex_04.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_Flat_QuotLoc_eq_at_zero_of_eqOn
import Theorems.hex_e7.hex_0a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_QuotLoc_coiso_of_count
import Theorems.hex_65.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_Flat_IsHolMarkingOn_mono
import Theorems.hex_7b.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_const_addEquiv_of_range_eq
import Theorems.hex_c0.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_const_of_section_mem_range
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_38.hex_59.Thm_GlobalTheory_T_holomorphic_lattice_family_local
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_01.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Regular_continuous_expCover_267707a2e3fe
import Theorems.hex_36.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_Regular_convex_logCover_7e1cb67a0f5e
import Theorems.hex_8f.hex_68.Thm_P2M_GroundTheory_Heights__Heights_Regular_expCover_mem_ball_a7e28df76d18
import Theorems.hex_1b.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_Regular_isOpen_logCover_5a352f02a4d1
import Theorems.hex_1f.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Regular_logCover_nonempty_2f09675a86df
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open Matrix Metric Filter Topology GroundTheory.Heights₂.Heights.Regular QuotLoc
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution : ∀ (n a g : ℕ) (_h : a ≤ n) (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (E : LinearMap.BilinForm ℤ Λ) (Γ : (Fin n → ℂ) → AddSubgroup (Fin g → ℂ)) (Hf : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ) (U : Set (Fin n → ℂ)) (Γ₀ : Submodule ℤ (Fin g → ℂ)) (S : Γ₀ → (Fin n → ℂ) → (Fin g → ℂ)), U = {z | z ∈ Metric.ball (0 : Fin n → ℂ) 1 ∧ ∀ i : Fin n, i.val < a → z i ≠ 0} → Module.finrank ℤ Λ = 2 * g → (∀ x, E x x = 0) → Function.Bijective E → (∀ z ∈ U, (Hf z).IsHermitian ∧ ∀ x : Fin g → ℂ, x ≠ 0 → 0 < (x ⬝ᵥ Hf z *ᵥ star x).re) → (∀ z₀ ∈ U, ∃ N : Set (Fin n → ℂ), IsOpen N ∧ z₀ ∈ N ∧ N ⊆ U ∧ ∃ P : (Fin n → ℂ) → (Λ →+ (Fin g → ℂ)), (∀ x, DifferentiableOn ℂ (fun z => P z x) N) ∧ ∀ z ∈ N, Function.Injective (P z) ∧ (P z).range = Γ z ∧ ∀ x y, (P z x ⬝ᵥ Hf z *ᵥ star (P z y)).im = E x y) → (∀ x, DifferentiableOn ℂ (S x) (Metric.ball 0 1) ∧ S x 0 = x ∧ ∀ z ∈ U, S x z ∈ Γ z) → (∀ x y z, S (x + y) z = S x z + S y z) → (∀ s : (Fin n → ℂ) → (Fin g → ℂ), ContinuousAt s 0 → (∀ z ∈ U, s z ∈ Γ z) → s 0 ∈ Γ₀) → Submodule.span ℂ (Γ₀ : Set (Fin g → ℂ)) = ⊤ → (∀ N : ℕ, 0 < N → ∃ T : Set (Γ₀ ⧸ LinearMap.range ((N : ℤ) • (LinearMap.id : Γ₀ →ₗ[ℤ] Γ₀))), Nat.card (Γ₀ ⧸ LinearMap.range ((N : ℤ) • (LinearMap.id : Γ₀ →ₗ[ℤ] Γ₀))) * Nat.card T = N ^ (2 * g) ∧ ∀ x y : Γ₀, Submodule.Quotient.mk x ∈ T → ∀ z ∈ U, ∃ k : ℤ, (S x z ⬝ᵥ Hf z *ᵥ star (S y z)).im = N * k) → ∃ L : LogPeriods n a g Λ, L.H = Hf ∧ ∀ w ∈ GroundTheory.Heights₂.Heights.Regular.logCover L.a_le, (L.P w).range = Γ (GroundTheory.Heights₂.Heights.Regular.expCover a w) := by
  intro n a g h Λ _ _ _ E Γ Hf U Γ₀ S hU hrank halt hbij hpos hloc hS hadd hlim hspan hcount
  subst hU
  haveI : Countable Λ := (Module.finBasis ℤ Λ).equivFun.injective.countable
  have hmem : ∀ w ∈ logCover h, expCover a w ∈ _ := fun w hw => expCover_mem_punctured h hw
  have hBo := isOpen_logCover h
  have hBc := convex_logCover h
  have hBp : IsPreconnected (logCover h) := hBc.isPreconnected
  have hBn := logCover_nonempty h
  have hdiff : DifferentiableOn ℂ (expCover (n := n) a) (logCover h) :=
    differentiable_expCover.differentiableOn

  obtain ⟨P, hPhol, hP0⟩ := GlobalTheory.T.holomorphic_lattice_family_local n g Λ (logCover h) hBo hBc
    (fun w => Γ (expCover a w)) (fun w u v => (u ⬝ᵥ Hf (expCover a w) *ᵥ star v).im)
    (fun x y => (E x y : ℝ)) (by
      intro w₀ hw₀
      obtain ⟨N, hNo, hz, hNU, P, hPh, hPp⟩ := hloc _ (hmem w₀ hw₀)
      refine ⟨logCover h ∩ expCover a ⁻¹' N,
        hBo.inter (hNo.preimage (continuous_expCover a)), ⟨hw₀, hz⟩, Set.inter_subset_left,
        fun w => P (expCover a w), fun x => ?_, fun w hw => hPp _ hw.2⟩
      exact (hPh x).comp (hdiff.mono Set.inter_subset_left) (fun w hw => hw.2))
  have hP : ∀ w ∈ logCover h, Function.Injective (P w) ∧ (P w).range = Γ (expCover a w) ∧
      ∀ x y, (P w x ⬝ᵥ Hf (expCover a w) *ᵥ star (P w y)).im = (E x y : ℝ) := hP0

  have hT : ∀ i : Fin a, ∃ T : Λ ≃+ Λ, ∀ w ∈ logCover h, ∀ x,
      P (w + Pi.single (Fin.castLE h i) (2 * Real.pi * Complex.I)) x = P w (T x) := by
    intro i
    refine exists_const_addEquiv_of_range_eq n g Λ Λ (logCover h) hBo hBp hBn P
      (fun w => P (w + Pi.single (Fin.castLE h i) (2 * Real.pi * Complex.I))) hPhol
      (fun x => ?_) (fun w hw => ?_)
    · refine (hPhol x).comp (differentiableOn_id.add_const _) (fun w hw => ?_)
      exact add_single_mem_logCover h i hw
    · have hw' := add_single_mem_logCover h i hw
      refine ⟨(hP w hw).1, (hP _ hw').1, ?_⟩
      rw [(hP w hw).2.1, (hP _ hw').2.1, expCover_add_single]
  choose T hT using hT

  have hsec : ∀ x : Γ₀, ∃ l : Λ, ∀ w ∈ logCover h, S x (expCover a w) = P w l := by
    intro x
    refine exists_const_of_section_mem_range n g Λ (logCover h) hBo hBp hBn P
      (fun w => S x (expCover a w)) hPhol ?_ (fun w hw => ?_)
    · exact (hS x).1.comp hdiff (fun w hw => expCover_mem_ball h hw)
    · rw [(hP w hw).2.1]
      exact (hS x).2.2 _ (hmem w hw)
  choose l hl using hsec
  obtain ⟨w₀, hw₀⟩ := hBn
  have ladd : ∀ x y, l (x + y) = l x + l y := by
    intro x y
    apply (hP w₀ hw₀).1
    rw [← hl _ w₀ hw₀, map_add, ← hl _ w₀ hw₀, ← hl _ w₀ hw₀, hadd]
  let lam : Γ₀ →ₗ[ℤ] Λ := (AddMonoidHom.mk' l ladd).toIntLinearMap
  have lam_apply : ∀ x, lam x = l x := fun _ => rfl
  have hcont : ∀ x : Γ₀, ContinuousAt (S x) 0 := fun x =>
    ((hS x).1.differentiableAt (ball_mem_nhds _ one_pos)).continuousAt
  have hlamz : ∀ x, ∀ z ∈ {z | z ∈ ball (0 : Fin n → ℂ) 1 ∧ ∀ i : Fin n, i.val < a → z i ≠ 0},
      ∃ w ∈ logCover h, expCover a w = z ∧ S x z = P w (lam x) := by
    intro x z hz
    obtain ⟨w, hw, rfl⟩ := exists_mem_logCover h hz
    exact ⟨w, hw, rfl, hl x w hw⟩
  have hinj : Function.Injective lam := by
    refine (injective_iff_map_eq_zero lam).2 fun x hx => ?_
    have h0 : S x 0 = (fun _ => 0 : (Fin n → ℂ) → (Fin g → ℂ)) 0 :=
      eq_at_zero_of_eqOn (a := a) (hcont x) continuousAt_const (fun z hz => by
        obtain ⟨w, hw, -, e⟩ := hlamz x z hz
        rw [e, hx, map_zero])
    exact Subtype.ext (by rw [← (hS x).2.1]; simpa using h0)
  have hsat : ∀ (k : ℤ) x, k ≠ 0 → k • x ∈ LinearMap.range lam → x ∈ LinearMap.range lam := by
    rintro k x hk ⟨y, hy⟩
    have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have hval : ∀ z ∈ {z | z ∈ ball (0 : Fin n → ℂ) 1 ∧ ∀ i : Fin n, i.val < a → z i ≠ 0},
        (k : ℂ)⁻¹ • S y z ∈ Γ z := by
      intro z hz
      obtain ⟨w, hw, rfl, e⟩ := hlamz y z hz
      have : (k : ℂ)⁻¹ • S y (expCover a w) = P w x := by
        rw [e, hy, map_zsmul, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, inv_mul_cancel₀ hkc, one_smul]
      rw [this, ← (hP w hw).2.1]
      exact ⟨x, rfl⟩
    have hy0 : (k : ℂ)⁻¹ • (y : Fin g → ℂ) ∈ Γ₀ := by
      have hc : ContinuousAt (fun z => (k : ℂ)⁻¹ • S y z) 0 :=
        ContinuousAt.comp (g := fun v : Fin g → ℂ => (k : ℂ)⁻¹ • v)
          (continuous_const_smul _).continuousAt (hcont y)
      have := hlim (fun z => (k : ℂ)⁻¹ • S y z) hc hval
      simpa [(hS y).2.1] using this
    refine ⟨⟨_, hy0⟩, ?_⟩
    have hky : k • (⟨_, hy0⟩ : Γ₀) = y := by
      apply Subtype.ext
      change k • ((k : ℂ)⁻¹ • (y : Fin g → ℂ)) = y
      rw [← Int.cast_smul_eq_zsmul ℂ, smul_smul, mul_inv_cancel₀ hkc, one_smul]
    apply smul_right_injective Λ hk
    change k • lam ⟨_, hy0⟩ = k • x
    rw [← map_zsmul, hky, hy]
  have hco := coiso_of_count E hbij halt lam hinj hsat (fun N hN => by
    obtain ⟨T', hcard, hdvd⟩ := hcount N hN
    refine ⟨T', by rw [hrank]; exact hcard, fun x y hx => ?_⟩
    obtain ⟨k, hk⟩ := hdvd x y hx _ (hmem w₀ hw₀)
    rw [hl x w₀ hw₀, hl y w₀ hw₀, (hP w₀ hw₀).2.2] at hk
    exact ⟨k, by exact_mod_cast hk⟩)
  let e : Γ₀ ≃ₗ[ℤ] LinearMap.range lam := LinearEquiv.ofInjective lam hinj
  have he : ∀ x : LinearMap.range lam, lam (e.symm x) = x := fun x => by
    have := congrArg Subtype.val (e.apply_symm_apply x)
    simpa [e] using this
  refine ⟨{ a_le := h, free := inferInstance, fin := inferInstance, rank := hrank, E := E, alt := halt,
            unimod := hbij, P := P, hol := hPhol, H := Hf,
            herm := fun w hw => (hpos _ (hmem w hw)).1,
            pos := fun w hw => (hpos _ (hmem w hw)).2,
            im := fun w hw => (hP w hw).2.2,
            T := fun i => (T i).toAddMonoidHom.toIntLinearMap,
            mono := fun i w hw x => hT i w hw x,
            W := LinearMap.range lam,
            coiso := fun x hx => ⟨1, one_ne_zero, by simpa using hco x hx⟩,
            s := fun x => S (e.symm x),
            s_hol := fun x => (hS _).1,
            s_eq := fun x w hw => by
              rw [hl _ w hw, ← lam_apply, he],
            span := ?_ }, rfl, fun w hw => (hP w hw).2.1⟩
  have hr : (Set.range fun x : LinearMap.range lam => S (e.symm x) 0) = (Γ₀ : Set (Fin g → ℂ)) := by
    ext u
    constructor
    · rintro ⟨x, rfl⟩
      simp only [(hS _).2.1]
      exact (e.symm x).2
    · intro hu
      refine ⟨e ⟨u, hu⟩, ?_⟩
      simp only [LinearEquiv.symm_apply_apply, (hS _).2.1]
  change Submodule.span ℂ (Set.range fun x : LinearMap.range lam => S (e.symm x) 0) = ⊤
  rw [hr]
  exact hspan
end GlobalTheory.CompanionTheory.Ar.Flat

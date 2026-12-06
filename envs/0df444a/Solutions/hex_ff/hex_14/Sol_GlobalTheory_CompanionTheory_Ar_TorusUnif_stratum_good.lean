-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TorusUnif.stratum_good
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:34:28.27978+00:00
-- url     : https://prove2.me/submissions/f40fef37-4ccd-474f-a7f3-64d05673b256

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_00.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelValueLift
import Definitions.hex_09.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsCompactSphere
import Definitions.hex_38.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianFiniteCoverTorusStatement
import Definitions.hex_18.hex_71.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusInjectiveOnOpenStatement
import Definitions.hex_91.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCocharacterLieModelStatement
import Definitions.hex_b5.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharValMultiplicativeStatement
import Definitions.hex_7f.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsFiniteTypeOverIntegersStatement
import Definitions.hex_d2.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AnalyticPointsFiniteCompactStatement
import Definitions.hex_18.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMetricFinitePullbackStatement
import Definitions.hex_24.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMetricTorusPullbackStatement
import Definitions.hex_f8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteSurjectiveLiftsPointsStatement
import Definitions.hex_94.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IrreducibleClosedIntegralSubschemeStatement
import Definitions.hex_84.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusSplitPullbackGenericStatement
import Definitions.hex_1e.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianSquareNormGramStatement
import Definitions.hex_e3.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianLieMetricHeight
import Theorems.hex_49.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_left_eq_iff
import Theorems.hex_5a.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_dualMap_comp
import Theorems.hex_1f.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_StratOpen_strat_open
import Theorems.hex_12.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_TorusUnif_dual_inl
import Theorems.hex_01.hex_4e.Thm_GlobalTheory_CompanionTheory_Ar_TorusUnif_exists_dual_basis
import Theorems.hex_bc.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_TorusUnif_gram_bound
import Theorems.hex_a7.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_TorusUnif_isGrpPullback_comp
import Theorems.hex_8b.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_TorusUnif_toXQ_fst
import Theorems.hex_95.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_TorusUnif_xq_facts
import Theorems.hex_c7.hex_9e.Thm_GlobalTheory_T_charVal_multiplicative
import Theorems.hex_2e.hex_fa.Thm_GlobalTheory_T_coords_finite_type_over_integers
import Theorems.hex_40.hex_50.Thm_GlobalTheory_T_exists_cocharacter_lie_model
import Theorems.hex_0a.hex_db.Thm_GlobalTheory_T_finite_surjective_lifts_points
import Theorems.hex_27.hex_3f.Thm_GlobalTheory_T_hermitian_square_norm_gram
import Theorems.hex_cd.hex_08.Thm_GlobalTheory_T_torus_injective_on_open
import Theorems.hex_27.hex_d6.Thm_GlobalTheory_T_torus_split_pullback_generic
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.semiabelian_finite_cover_torus : GlobalTheory.Published.SemiAbelianHomExtension → ∀ (Z : Scheme.{0}) [IsIntegral Z] (s : Z ⟶ Sp ℚ) [LocallyOfFiniteType s] [QuasiCompact s] (G : Over Z) [GrpObj G], IsSemiAbelian G → ∃ (Z' : Scheme.{0}) (_ : IsIntegral Z') (π : Z' ⟶ Z) (G' : Over Z') (_ : GrpObj G') (φ : G'.left ⟶ G.left) (X : Type) (_ : AddCommGroup X) (_ : Module.Free ℤ X) (_ : Module.Finite ℤ X) (u : splitTorus Z' X ⟶ G') (U : Z.Opens), IsFinite π ∧ Surjective π ∧ IsNormalScheme Z' ∧ IsGrpPullback G' G π φ ∧ IsMonHom u ∧ (U : Set Z).Nonempty ∧ ∀ (k : Type) [Field k] (x : Sp k ⟶ Z'), ⊤ ≤ (x ≫ π) ⁻¹ᵁ U → (∀ (A : Type) [CommRing A] (g : k →+* A) (t : Over.mk (spMap g ≫ x) ⟶ splitTorus Z' X), t ≫ u = 1 → t = 1) ∧ ∀ (Gk : Over (Sp k)) [GrpObj Gk] (ψ : Gk.left ⟶ G'.left), IsGrpPullback Gk G' x ψ → ∀ τ : TorusExtension Gk, letI := τ.grpB; ∀ (A : Type) [CommRing A] (g : k →+* A) (p : Over.mk (spMap g) ⟶ Gk), p ≫ τ.q = 1 ↔ ∃ t : Over.mk (spMap g ≫ x) ⟶ splitTorus Z' X, (t ≫ u).left = p.left ≫ ψ := by
  first | exact @GlobalTheory.CompanionTheory.Ar.StratOpen.strat_open | exact GlobalTheory.CompanionTheory.Ar.StratOpen.strat_open | (intros; apply GlobalTheory.CompanionTheory.Ar.StratOpen.strat_open <;> assumption)
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped CategoryTheory.Obj
theorem solution : GlobalTheory.Published.SemiAbelianHomExtension → ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (K : Type) [Fintype K]
    (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (ξ : Sp Ω ⟶ X), (∀ q : X, genPt ξ ⤳ q) →
    CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) → ∀ (G : Over X) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G →
    ∀ (Li : Type) [AddCommGroup Li] [Module Ω Li] (M : LieModel G ξ Li) (h : LieMetric M y)
    (Z : Scheme.{0}) [IsIntegral Z] (i : Z ⟶ XQ X), IsClosedImmersion i →
    ∃ (U : Z.Opens) (C : ℝ), (U : Set Z).Nonempty ∧ 1 ≤ C ∧ ∀ (L : Type) [Field L] [NumberField L] (z : Sp (𝓞 L) ⟶ X)
      (GK : Over (Sp L)) [GrpObj GK] (φ : GK.left ⟶ G.left) (τ : TorusExtension GK),
      IsGrpPullback GK G (spMap (algebraMap (𝓞 L) L) ≫ z) φ → ∀ zZ : Sp L ⟶ Z,
      zZ ≫ i = toXQ (spMap (algebraMap (𝓞 L) L) ≫ z) → ⊤ ≤ zZ ⁻¹ᵁ U → GoodAt h C z φ τ := by
  intro hFC X Ω _ K _ J _ y ξ hall hT G _ _ hG Li _ _ M h Z _ i hi
  have hfin := GlobalTheory.T.coords_finite_type_over_integers X Ω K J y ξ hall hT
  obtain ⟨hq1, hq2, hq3, hq4⟩ := xq_facts X hfin
  haveI := hG.smooth
  haveI := hG.separated
  let s : Z ⟶ Sp ℚ := i ≫ XQ.snd X
  haveI : LocallyOfFiniteType s := inferInstance
  haveI : QuasiCompact s := inferInstance
  let io : Z ⟶ X := i ≫ XQ.fst X
  have hGZ : IsSemiAbelian ((Over.pullback io).obj G) := IsSemiAbelian.pullback io G hG
  obtain ⟨Z', hZ', π, G', hG', φ', Xc, _, _, _, u, U, hπf, hπs, hnorm, hpb, hu, hU, hpt⟩ :=
    GlobalTheory.T.semiabelian_finite_cover_torus hFC Z s ((Over.pullback io).obj G) hGZ
  let f : Z' ⟶ XQ X := π ≫ i
  haveI hff : IsFinite f := inferInstance
  have hP : IsGrpPullback G' G (f ≫ XQ.fst X) (φ' ≫ pullback.fst G.hom io) := by
    have := isGrpPullback_comp (isGrpPullback_pullback G io) hpb
    simpa [f, io, CategoryTheory.Category.assoc] using this
  haveI : IsLocallyNoetherian Z' := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : IsSeparated G'.hom := by
    have h1 : IsSeparated ((Over.pullback io).obj G).hom := (IsSemiAbelian.separated (G := (Over.pullback io).obj G))
    exact MorphismProperty.of_isPullback (P := @IsSeparated) hpb.1 h1
  obtain ⟨r, ⟨β⟩⟩ := exists_dual_basis Xc
  have hU' : ((π ⁻¹ᵁ U : Z'.Opens) : Set Z').Nonempty := by
    obtain ⟨p, hp⟩ := hU
    obtain ⟨q, rfl⟩ := hπs.surj p
    exact ⟨q, hp⟩
  have hinj0 := GlobalTheory.T.torus_injective_on_open Z' G' Xc u (π ⁻¹ᵁ U) hU' (fun k _ x hx A _ g t ht => (hpt k x hx).1 A g t ht)
  obtain ⟨C, hC, hb⟩ := gram_bound X Ω K J y ξ hall hT G Li M h Z' f hff G' _ hP Xc u
    (fun zc Mz hMz δ hδ => hinj0 ℂ zc Mz hMz δ hδ) r β
  refine ⟨U, C, hU, hC, ?_⟩
  intro L _ _ z GK _ φ τ hGK zZ hzZ hzU
  letI := τ.addCommGroup
  let Lb := AlgebraicClosure L
  obtain ⟨x, hx⟩ := GlobalTheory.T.finite_surjective_lifts_points Z' Z π hπf hπs L zZ
  have hxρ : x ≫ f ≫ XQ.fst X = spMap (algebraMap L Lb) ≫ (spMap (algebraMap (𝓞 L) L) ≫ z) := by
    have e : zZ ≫ i ≫ XQ.fst X = spMap (algebraMap (𝓞 L) L) ≫ z := by
      rw [← CategoryTheory.Category.assoc, hzZ, toXQ_fst]
    simp only [f, CategoryTheory.Category.assoc]
    rw [reassoc_of% hx, e]
  have hxU : ⊤ ≤ (x ≫ π) ⁻¹ᵁ U := by
    rw [hx]
    intro p _
    have h1 : spMap (algebraMap L (AlgebraicClosure L)) p ∈ zZ ⁻¹ᵁ U := hzU (TopologicalSpace.Opens.mem_top _)
    simpa using h1
  obtain ⟨hi1, hi2⟩ := hpt Lb x hxU
  obtain ⟨e, he⟩ := GlobalTheory.T.torus_split_pullback_generic X Z' G G' (f ≫ XQ.fst X) _ hP Xc u L Lb x _ hxρ GK φ hGK τ hi1 hi2
  refine ⟨r, β.map (dualEquiv e), fun MT hMT B MB hF ε hε σ w => ?_⟩
  letI : Algebra L ℂ := σ.toAlgebra
  let σ' : Lb →+* ℂ := (IsAlgClosed.lift : Lb →ₐ[L] ℂ).toRingHom
  have hσ' : σ'.comp (algebraMap L Lb) = σ := by
    ext a
    exact (IsAlgClosed.lift : Lb →ₐ[L] ℂ).commutes a
  let zc : Sp ℂ ⟶ Z' := spMap σ' ≫ x
  let c : 𝓞 L →+* ℂ := σ.comp (algebraMap (𝓞 L) L)
  let zX : Sp ℂ ⟶ X := spMap c ≫ z
  have hzX : zc ≫ f ≫ XQ.fst X = zX := by
    have e1 : spMap σ' ≫ spMap (algebraMap L Lb) ≫ spMap (algebraMap (𝓞 L) L) = spMap c := by
      rw [LieTangent.spec_comp, LieTangent.spec_comp]
      simp only [c, ← RingHom.comp_assoc, hσ']
    show (spMap σ' ≫ x) ≫ f ≫ XQ.fst X = spMap c ≫ z
    rw [CategoryTheory.Category.assoc, hxρ, ← e1]
    simp only [CategoryTheory.Category.assoc]
  obtain ⟨Mz, hMz⟩ := GlobalTheory.T.exists_cocharacter_lie_model Z' Xc ℂ zc
  let v : Fin r → (epsAt zX ⟶ G) := fun a => LieTangent.epsBase c rfl ≫ MB.pt (ε a)
  have hv : ∀ a, (v a).left = (Mz.pt ((Int.castAddHom ℂ).comp (β a)) ≫ u).left ≫ (φ' ≫ pullback.fst G.hom io) := by
    intro a
    set δ' : τ.X →+ L := (Int.castAddHom L).comp ((β.map (dualEquiv e)) a) with hδ'
    let a0 : Sp (DualNumber L) ⟶ Sp L := (epsAt (𝟙 (Sp L))).hom
    let g1 : DualNumber L →+* DualNumber ℂ := dualMap σ
    let t' : Over.mk (spMap g1 ≫ a0) ⟶ splitTorus (Sp L) τ.X :=
      Over.homMk (spMap g1 ≫ (MT.pt δ').left) (by
        have := Over.w (MT.pt δ')
        simp only [Over.mk_hom, CategoryTheory.Category.assoc] at this ⊢
        rw [this]
        rfl)
    have hchar : ∀ χ, charVal t' χ = charVal (Mz.pt ((Int.castAddHom ℂ).comp (β a))) (e χ) := by
      intro χ
      have e1 := (GlobalTheory.T.charVal_multiplicative (Sp L) τ.X (DualNumber L) a0).2.2.2.2.2 (DualNumber ℂ) g1 (MT.pt δ') t' rfl χ
      rw [e1, hMT, hMz]
      simp only [g1, hδ']
      ext <;> simp [dualMap, dualEquiv]
    have e2 := he (DualNumber ℂ) ((algebraMap ℂ (DualNumber ℂ)).comp σ') (epsAt zc).hom (by
        show _ = Spec.map _ ≫ spMap σ' ≫ x
        rw [← CategoryTheory.Category.assoc, LieTangent.spec_comp]) (spMap g1 ≫ a0) (by
        show _ = spMap g1 ≫ Spec.map (CommRingCat.ofHom (algebraMap L (DualNumber L))) ≫ 𝟙 _
        rw [CategoryTheory.Category.comp_id, LieTangent.spec_comp]
        have e0 : ((algebraMap ℂ (DualNumber ℂ)).comp σ').comp (algebraMap L Lb) = g1.comp (algebraMap L (DualNumber L)) := by
          refine RingHom.ext fun a => ?_
          show algebraMap ℂ (DualNumber ℂ) (σ' (algebraMap L Lb a)) = dualMap σ (algebraMap L (DualNumber L) a)
          rw [dual_inl]
          exact congrArg (algebraMap ℂ (DualNumber ℂ)) (congrArg (fun q => q a) hσ')
        rw [e0]) (Mz.pt ((Int.castAddHom ℂ).comp (β a))) t' hchar
    refine Eq.trans ?_ e2.symm
    have e3 := hε a
    unfold LieModel.Lifts at e3
    have e4 : (v a).left = spMap (dualMap c) ≫ (MB.pt (ε a)).left :=
      (LieTangent.left_eq_iff _ _ _ _).2 rfl
    rw [e4]
    have e5 : spMap (dualMap c) = spMap g1 ≫ spMap (dualMap (algebraMap (𝓞 L) L)) := by
      rw [LieTangent.spec_comp, ← RootHt.dualMap_comp]
    rw [e5, CategoryTheory.Category.assoc, ← e3, Over.comp_left]
    show _ = ((spMap g1 ≫ (MT.pt δ').left) ≫ τ.i.left) ≫ φ
    simp only [CategoryTheory.Category.assoc, Over.comp_left]
    rfl
  obtain ⟨hlo, hhi⟩ := hb zc zX hzX Mz hMz v hv w
  have hΓ : ∀ a b, RootHt.gramAt h zX v a b = (B.metric.form σ).inner ((1 : GroundTheory.Heights₂.Heights.ComplexAt σ) ⊗ₜ[𝓞 L] ε a)
      ((1 : GroundTheory.Heights₂.Heights.ComplexAt σ) ⊗ₜ[𝓞 L] ε b) := by
    intro a b
    exact (hF σ (ε a) (ε b) (v a) (v b) rfl rfl).symm
  rw [GlobalTheory.T.hermitian_square_norm_gram L B σ r ε _ hΓ w]
  exact ⟨hlo, hhi⟩

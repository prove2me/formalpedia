-- Prove2me | solution 1 for GlobalTheory.SmallJets.torus_jets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:33:55.622669+00:00
-- url     : https://prove2.me/submissions/073889a2-e2c8-44c7-8c74-26293aaa1d7d

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_82.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_UnivChartLoc
import Definitions.hex_b6.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallCombinationStrictMinMod
import Definitions.hex_a2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDivOfExpandsAt
import Definitions.hex_9e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralFamilyOfStrictMin
import Definitions.hex_de.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MemBasicOpenOfIsUnit
import Definitions.hex_17.hex_16.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_KerJetAugEqSpanTorusUnionQuotient
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_GermEvalOneStandardPointSelf
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_b4.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallCharactersSpanJets
import Theorems.hex_31.hex_1b.Thm_GlobalTheory_SmallJets_isUnit_of_aug
import Theorems.hex_15.hex_64.Thm_GlobalTheory_SmallJets_isLocalRing_of_aug
import Theorems.hex_99.hex_e4.Thm_GlobalTheory_SmallJets_eq_top_of_monomials
import Theorems.hex_da.hex_07.Thm_GlobalTheory_SmallJets_exists_val_local
import Theorems.hex_1c.hex_e8.Thm_GlobalTheory_SmallJets_bijective_germOf
import Theorems.hex_24.hex_20.Thm_GlobalTheory_SmallJets_cst_spMap
import Theorems.hex_17.hex_6a.Thm_GlobalTheory_SmallJets_exists_unit_prod
import Theorems.hex_cd.hex_be.Thm_GlobalTheory_SmallJets_ker_jetAug_eq
import Theorems.hex_99.hex_e2.Thm_GlobalTheory_SmallJets_ker_fst_sq
import Theorems.hex_7e.hex_1e.Thm_GlobalTheory_SmallJets_spMap_closedPoint_dual
import Theorems.hex_0e.hex_8f.Thm_GlobalTheory_SmallJets_one_add_normalised
import Theorems.hex_db.hex_23.Thm_GlobalTheory_ChartBaseChange_isUnivChart_baseChange
import Theorems.hex_0b.hex_79.Thm_GlobalTheory_ChartBaseChange_jetCoeff_zR
import Theorems.hex_37.hex_40.Thm_GlobalTheory_ChartBaseChange_push_spMap
import Theorems.hex_aa.hex_06.Thm_GlobalTheory_ChartBaseChange_push_surjective
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_7c.hex_7e.Thm_GlobalTheory_IntegralJets_germOf_eq
import Theorems.hex_04.hex_61.Thm_GlobalTheory_IntegralJets_germOf_hom
import Theorems.hex_77.hex_dd.Thm_GlobalTheory_JetGenerators_spMap_jetAug
import Theorems.hex_79.hex_2d.Thm_GlobalTheory_splitTorusPointsEquiv_val
import Theorems.hex_48.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isUnit_of_aug
import Theorems.hex_7e.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jetAug_zR
import Theorems.hex_7e.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jet_ext
import Theorems.hex_ea.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Chart_ker_jetAug_pow
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_68.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_jetAug_alt
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SmallJets
open Chart ChartBaseChange
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G) (e : ℕ)
namespace GlobalTheory.SmallJets
theorem _root_.solution (hk : IsField (R ⧸ I ^ (e + 1))) (c : D.toPre.P.A.left → D.toPre.P.L.ι)
    (hc : ∀ x, x ∈ D.toPre.P.L.U (c x)) {d g : ℕ} (n : ℕ) (x : ∀ m : ℕ, sp (R₀ := R) (JetR R (Fin d) m) ⟶ G)
    (hx : IsUnivChart G d x) (xB : ∀ m : ℕ, sp (R₀ := R) (JetR R (Fin g) m) ⟶ D.toPre.P.A)
    (hxB : IsUnivChart D.toPre.P.A g xB) {r : ℕ} (b : Module.Basis (Fin r) ℤ D.toPre.X)
    [IsLocalRing (JetR (R ⧸ I ^ (e + 1)) (Fin d) n)] [IsLocalRing (JetR R (Fin g) n)] :
    ∃ (p : Sp (JetR (R ⧸ I ^ (e + 1)) (Fin d) n) ⟶ (thickObj R I e G).left)
      (f : JetR R (Fin g) n →+* JetR (R ⧸ I ^ (e + 1)) (Fin d) n) (v : D.toPre.X → (JetR (R ⧸ I ^ (e + 1)) (Fin d) n)ˣ),
      p ≫ fGl I G e = Geo.Tor.spMap (jetCoeff R (R ⧸ I ^ (e + 1)) (Fin d) n).toRingHom ≫ (x n).left ∧
      p ≫ pGl U e = Geo.Tor.spMap f ≫ (xB n).left ∧ Geo.Tor.spMap f (closedPoint _) = closedPoint _ ∧
      (∀ χ, (val (tG U e χ) p (closedPoint _) (fun ψ => c (ψ (closedPoint _)))).val =
        IntegralJets.germOf (closedPoint _) (v χ).val) ∧
      ∀ N : AddSubgroup (JetR (R ⧸ I ^ (e + 1)) (Fin d) n),
        (∀ a : Fin r → ℕ, ∑ j, a j ≤ n → ∀ s, f s * v (∑ j, a j • b j) ∈ N) → N = ⊤ := by
  have hloc : IsLocalRing (R ⧸ I ^ (e + 1)) := by letI := hk.toField; infer_instance
  have hmk : IsLocalHom (algebraMap R (R ⧸ I ^ (e + 1))) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have hG : IsGrpPullback (thickObj R I e G) G (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I ^ (e + 1)))))
    (pullback.fst G.hom (thick R I e)) := isGrpPullback_pullback G (thick R I e)
  have hB : IsGrpPullback (thickObj R I e D.toPre.P.A) D.toPre.P.A
    (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I ^ (e + 1)))))
    (pullback.fst D.toPre.P.A.hom (thick R I e)) := isGrpPullback_pullback _ (thick R I e)
  choose x' hx' using fun m => push_surjective hG (Chart.spMap (jetCoeff R (R ⧸ I ^ (e + 1)) (Fin d) m) ≫ x m)
  choose xB' hxB' using fun m => push_surjective hB (Chart.spMap (jetCoeff R (R ⧸ I ^ (e + 1)) (Fin g) m) ≫ xB m)
  have hu := isUnivChart_baseChange hG hx hx'
  have huB := isUnivChart_baseChange hB hxB hxB'
  have hq := (U.gt e).q_hom
  obtain ⟨ψ, ⟨hψa, hψ⟩, -⟩ := huB.2.2 _ (jetAug _ (Fin d) n) n (ker_jetAug_pow _ _) (x' n ≫ (U.gt e).q)
    (by rw [← Category.assoc, spMap_jetAug_alt hu n, MonObj.one_comp])
  let p : Sp (JetR (R ⧸ I ^ (e + 1)) (Fin d) n) ⟶ (thickObj R I e G).left := (x' n).left
  let fa : JetR R (Fin g) n →ₐ[R] JetR (R ⧸ I ^ (e + 1)) (Fin d) n :=
    (ψ.restrictScalars R).comp (jetCoeff R (R ⧸ I ^ (e + 1)) (Fin g) n)
  let f := fa.toRingHom
  have hp : p ≫ pGl U e = Geo.Tor.spMap f ≫ (xB n).left := by
    have e1 : push hB (x' n ≫ (U.gt e).q) = Chart.spMap fa ≫ xB n := by
      rw [hψ, push_spMap, hxB', ← Category.assoc, Chart.spMap_comp]
    exact (Category.assoc _ _ _).symm.trans (congrArg (·.left) e1)
  have hfa : ∀ s, jetAug _ (Fin d) n (f s) = algebraMap R _ (jetAug R (Fin g) n s) := fun s =>
    AlgHom.congr_fun (jet_ext (ψ₁ := ((jetAug _ (Fin d) n).restrictScalars R).comp fa)
      (ψ₂ := (Algebra.ofId R _).comp (jetAug R (Fin g) n)) fun j => by
        show (jetAug _ (Fin d) n).comp ψ (jetCoeff R (R ⧸ I ^ (e + 1)) (Fin g) n (zR n j)) =
          algebraMap R _ (jetAug R (Fin g) n (zR n j))
        rw [hψa, jetCoeff_zR, jetAug_zR, jetAug_zR, map_zero]) s
  have hfl : IsLocalHom f := ⟨fun s hs => isUnit_of_aug _ (ker_jetAug_pow (R := R) (Fin g) n)
    (hmk.1 _ (hfa s ▸ hs.map (jetAug _ (Fin d) n)))⟩
  have hfc : Geo.Tor.spMap f (closedPoint _) = closedPoint _ := IsLocalRing.comap_closedPoint f
  choose v hv using fun χ => exists_val_local c hc p (tG U e χ)
  have hv1 : ∀ χ, (val (tG U e χ) p (closedPoint _) (fun ψ => c (ψ (closedPoint _)))).val =
      IntegralJets.germOf (closedPoint _) (v χ).val := fun χ => by
    have := hv χ _ (𝟙 _) _ rfl
    rw [Category.id_comp] at this
    exact this.trans (IntegralJets.germOf_eq _ _).symm
  have hmul : ∀ χ χ', ∃ u : (JetR R (Fin g) n)ˣ, (v (χ + χ')).val * f u = v χ * v χ' := by
    intro χ χ'
    have hJ : Good (Z := Sp (JetR (R ⧸ I ^ (e + 1)) (Fin d) n)) D.toPre.P.L (closedPoint _)
      (fun ψ => c (ψ (closedPoint _))) := fun ψ => hc _
    let m : D.toPre.P.A ⟶ G3 D.toPre.P.A :=
      lift (toUnit _ ≫ D.toPre.c χ) (lift (toUnit _ ≫ D.toPre.c χ') (𝟙 _))
    obtain ⟨u, hu⟩ := exists_val_local (φ := thφ D.toPre.P.A (x3 D.toPre.P.A)) (ε := thε) c hc
      ((xB n).left ≫ m.left) D.toPre.cub.t
    have e1 : lift (toUnit _ ≫ D.toPre.c χ) (lift (toUnit _ ≫ D.toPre.c χ') (U.gt e).pG) = (U.gt e).pG ≫ m := by
      simp only [m, comp_lift, ← Category.assoc, comp_toUnit, Category.comp_id]
    have e2 : p ≫ (lift (toUnit _ ≫ D.toPre.c χ) (lift (toUnit _ ≫ D.toPre.c χ') (U.gt e).pG)).left =
        Geo.Tor.spMap f ≫ (xB n).left ≫ m.left := by
      rw [e1, ← Category.assoc, ← hp, Category.assoc]
      rfl
    have h := (val_mul hJ _ _ _).symm.trans ((val_corr hJ ((U.gt e).t_mul χ χ') p).trans (val_mul hJ _ _ _))
    have h2 := ((congrArg Units.val ((val_pull hJ _ _ p).trans (congrArg (fun q => val _ q _ _) e2))).trans
      (hu _ _ _ hfc)).trans (cst_spMap f _ _)
    refine ⟨u, (bijective_germOf _).1 ?_⟩
    rw [map_mul, map_mul, ← hv1, ← hv1, ← hv1, ← h2]
    exact congrArg Units.val h
  refine ⟨p, f, v, congrArg (·.left) (hx' n), hp, hfc, hv1, fun N hN => ?_⟩
  let aug := jetAug (R ⧸ I ^ (e + 1)) (Fin d) n
  let w : Fin r → (R ⧸ I ^ (e + 1))ˣ := fun j => Units.map aug.toRingHom.toMonoidHom (v (b j))
  let T : Fin r → JetR (R ⧸ I ^ (e + 1)) (Fin d) n := fun j => algebraMap _ _ (w j)⁻¹.val * v (b j) - 1
  have hconst : ∀ a : R ⧸ I ^ (e + 1), ∃ s, f s = algebraMap _ _ a := fun a => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨algebraMap R _ a, fa.commutes a⟩
  have hker := ker_jetAug_eq _ hk _ r b _ _ _ _ hq (U.gt e).i_hom (U.gt e).isKernel d g n x' xB' hu huB ψ hψ T
    (fun j => by
      simp only [T]
      rw [map_sub, map_mul, AlgHom.commutes, map_one, sub_eq_zero]
      exact (w j).inv_mul) ?_
  · refine eq_top_of_monomials f _ n (ker_jetAug_pow _ _) (fun a => ?_) (fun j => v (b j)) _ hker ?_ N
      fun a ha s => ?_
    · obtain ⟨s, hs⟩ := hconst (aug a)
      exact ⟨s, by rw [hs]; simp [RingHom.mem_ker, aug]⟩
    · rintro _ (⟨j, rfl⟩ | ⟨l, rfl⟩)
      · obtain ⟨s, hs⟩ := hconst (w j)⁻¹.val
        exact Or.inr ⟨j, s, -1, by rw [hs, map_neg, map_one, ← sub_eq_add_neg]⟩
      · exact Or.inl ⟨zR n l, congrArg ψ (jetCoeff_zR n l).symm⟩
    · obtain ⟨u, hu⟩ := exists_unit_prod f v hmul b a
      rw [← hu, mul_comm (v _).val, ← _root_.mul_assoc, ← map_mul]
      exact hN a ha _
  intro φ y hy j
  have hD : IsLocalRing (DualNumber (R ⧸ I ^ (e + 1))) := isLocalRing_of_aug _ (ker_fst_sq _)
  let φ₀ : JetR (R ⧸ I ^ (e + 1)) (Fin d) n →ₐ[R ⧸ I ^ (e + 1)] DualNumber (R ⧸ I ^ (e + 1)) :=
    (Algebra.ofId _ _).comp aug
  have h0 : Chart.spMap φ₀ ≫ x' n = 1 := JetGenerators.spMap_jetAug hu n
  have hJ : Good (Z := Sp (DualNumber (R ⧸ I ^ (e + 1)))) D.toPre.P.L (closedPoint _)
    (fun ψ => c (ψ (closedPoint _))) := fun ψ => hc _
  have h := TorusCoord.val_t_act (U.gt e) y 1 (b j) (𝟙 _) _ _ hJ
  have e1 : 𝟙 _ ≫ ((y ≫ (U.gt e).i) * 1).left = Geo.Tor.spMap φ.toRingHom ≫ p :=
    (Category.id_comp _).trans (congrArg (·.left) ((_root_.mul_one _).trans hy.symm))
  have e2 : 𝟙 _ ≫ (1 : sp (DualNumber (R ⧸ I ^ (e + 1))) ⟶ thickObj R I e G).left = Geo.Tor.spMap φ₀.toRingHom ≫ p :=
    (Category.id_comp _).trans (congrArg (·.left) h0.symm)
  replace h := (congrArg (fun q => val (tG U e (b j)) q _ _) e1).symm.trans
    (h.trans (congrArg (fun q => _ * val (tG U e (b j)) q _ _) e2))
  have h1 := (hv (b j) _ _ _ (spMap_closedPoint_dual hk φ)).trans (cst_spMap _ _ _)
  have h2 := (hv (b j) _ _ _ (spMap_closedPoint_dual hk φ₀)).trans (cst_spMap _ _ _)
  let χ : DualNumber (R ⧸ I ^ (e + 1)) := (Scheme.ΓSpecIso (CommRingCat.of (DualNumber (R ⧸ I ^ (e + 1))))).hom.hom
    (y.left.appTop.hom (charUnit _ _ (b j)).val)
  have h3 : (gm (𝟙 (Sp (DualNumber (R ⧸ I ^ (e + 1))))) (closedPoint _) ⊤
      (splitTorusPointsEquiv _ D.toPre.X _ y (Multiplicative.ofAdd (b j)))).val =
      IntegralJets.germOf (closedPoint _) χ :=
    (gs_unit _ _ ⊤ trivial _).symm.trans ((congrArg (gs _ _ ⊤) (splitTorusPointsEquiv_val _ _ _ y (b j))).trans
      (IntegralJets.germOf_hom _ _).symm)
  have h4 : φ (v (b j)) = χ * algebraMap _ _ (w j).val := (bijective_germOf _).1
    (h1.symm.trans ((congrArg Units.val h).trans ((congrArg₂ (· * ·) h3 h2).trans (map_mul _ _ _).symm)))
  exact (congrArg _ (one_add_normalised φ _ _ χ h4)).trans (Iso.hom_inv_id_apply _ _)
end GlobalTheory.SmallJets

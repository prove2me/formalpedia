-- Prove2me | solution 1 for GlobalTheory.thetaValue_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:58:07.426879+00:00
-- url     : https://prove2.me/submissions/80b79320-9962-4d8d-a922-daba658bf43d

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_c3.hex_46.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHomStatement
import Definitions.hex_9b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConnectionLinearInSectionStatement
import Definitions.hex_b7.hex_05.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicSumTriangularFrameChangeStatement
import Definitions.hex_f7.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaValueWeightTriangularFrame
import Theorems.hex_74.hex_34.Thm_GlobalTheory_ThetaValueWeight_appLE_id
import Theorems.hex_39.hex_db.Thm_GlobalTheory_ThetaValueWeight_unit_mul_finsum
import Theorems.hex_a5.hex_66.Thm_GlobalTheory_ThetaValueWeight_isVtOver_scale
import Theorems.hex_cb.hex_02.Thm_GlobalTheory_ThetaValueWeight_isUUOver_scale
import Theorems.hex_72.hex_dd.Thm_GlobalTheory_ThetaValueWeight_exists_reframe
import Theorems.hex_f5.hex_c7.Thm_GlobalTheory_ThetaValueWeight_gen_eq
import Theorems.hex_5e.hex_5e.Thm_GlobalTheory_ThetaValueWeight_map_wchar
import Theorems.hex_24.hex_26.Thm_GlobalTheory_ThetaValueWeight_isUnit_wchar
import Theorems.hex_72.hex_2e.Thm_GlobalTheory_ThetaValueWeight_sum_eq
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_a8.hex_ab.Thm_GlobalTheory_FramedBaseChange_appLE_eq_of_eq
import Theorems.hex_57.hex_7c.Thm_GlobalTheory_FramedBaseChange_chart_le
import Theorems.hex_6e.hex_35.Thm_GlobalTheory_FramedBaseChange_pulledGroup_hom_ext
import Theorems.hex_aa.hex_f3.Thm_GlobalTheory_FramedBaseChange_spec_comp
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_18.hex_85.Thm_GlobalTheory_T_exists_framedPoint_baseChange_algHom
import Theorems.hex_10.hex_3f.Thm_GlobalTheory_TriangularFrame_sum_eq
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.restrictPoints_val


section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaValueWeight
section Scale
variable {X : Scheme.{0}} (A : Over X) [GrpObj A]
variable [IsCommMonObj A] (L : RigLB A)
end Scale
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
private lemma dualMap_comp_epsMul_cusp_form_evaluations {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (a : S) :
    (dualMap f).comp (epsMul a) = (epsMul (f a)).comp (dualMap f) := by
  refine RingHom.ext fun x => TrivSqZeroExt.ext ?_ ?_ <;> simp [dualMap, epsMul, mul_comm]
private lemma dualMap_comp_algebraMap_cusp_form_evaluations {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) :
    (dualMap f).comp (algebraMap S (DualNumber S)) = (algebraMap T (DualNumber T)).comp f := by
  refine RingHom.ext fun x => TrivSqZeroExt.ext ?_ ?_ <;> simp [dualMap, TrivSqZeroExt.algebraMap_eq_inl]
private lemma appLE_appLE_eq_of_comp_eq {X Y Z₁ Z₂ : Scheme.{0}} (p : X ⟶ Y) (f₁ : Y ⟶ Z₁) (f₂ : X ⟶ Z₂) (g : Z₂ ⟶ Z₁)
    (e : p ≫ f₁ = f₂ ≫ g) (W : Y.Opens) (W' : X.Opens) (h : W' ≤ p ⁻¹ᵁ W) (h₁ : W ≤ f₁ ⁻¹ᵁ ⊤)
    (h₂ : W' ≤ f₂ ⁻¹ᵁ ⊤) (r : Γ(Z₁, ⊤)) :
    (p.appLE W W' h).hom ((f₁.appLE ⊤ W h₁).hom r) = (f₂.appLE ⊤ W' h₂).hom (g.appTop.hom r) := by
  exact congrArg (fun q => (CommRingCat.Hom.hom q) r)
    ((Scheme.Hom.appLE_comp_appLE p f₁ ⊤ W W' h₁ h).trans ((FramedBaseChange.appLE_eq_of_eq e ⊤ W' _ _).trans
      ((Scheme.Hom.appLE_comp_appLE f₂ g ⊤ (g ⁻¹ᵁ ⊤) W' le_rfl h₂).symm.trans
        (show g.appLE ⊤ (g ⁻¹ᵁ ⊤) le_rfl ≫ f₂.appLE (g ⁻¹ᵁ ⊤) W' h₂ = g.app ⊤ ≫ f₂.appLE ⊤ W' h₂ by
          rw [Scheme.Hom.app_eq_appLE]
          rfl))))
private theorem frBor_units_map_of_frMap {S T : Type} [CommRing S] [Algebra c.F S] [CommRing T] [Algebra c.F T]
    (φ : S →ₐ[c.F] T) {t : Ix Dw → Sˣ} {y : FrPt Xo c S} {z : FrPt Xo c T} (d₀ : Reframe y) (d : Reframe z)
    (hb : FrBor t y d₀.pt) (hz : FrMap φ y z) (hz' : FrMap φ d₀.pt d.pt) :
    FrBor (fun i => Units.map (φ : S →* T) (t i)) z d.pt := by
  have hg := gen_eq d₀ hb
  obtain ⟨-, hu, -⟩ := hb
  obtain ⟨zx, zu, pz, hzs, hzf, hzm⟩ := hz
  obtain ⟨-, zu', pz', hzs', hzf', hzm'⟩ := hz'
  have e : pz' = pz := FramedBaseChange.pulledGroup_hom_ext pz' pz (hzs'.trans hzs.symm) (hzf'.trans hzf.symm)
  subst e
  refine ⟨rfl, ?_, 𝟙 _, Category.id_comp _, Category.id_comp _, ?_⟩
  · intro τ i
    obtain ⟨cf, h1, h2, h3⟩ := hu τ i
    refine ⟨fun j => φ (cf j), by simp [h1], fun j hj => by simp [h2 j hj], ?_⟩
    rw [zu' τ i]
    obtain ⟨u, hu1, hu2⟩ := h3
    let g : tEps z.x ⟶ tEps y.x := Over.homMk (spMap (dualMap φ.toRingHom)) (by
      show spMap (dualMap φ.toRingHom) ≫ spMap (algebraMap S (DualNumber S)) ≫ y.x =
        spMap (algebraMap T (DualNumber T)) ≫ z.x
      rw [zx, ← Category.assoc, ← Category.assoc, ← FramedBaseChange.spec_comp, ← FramedBaseChange.spec_comp,
        dualMap_comp_algebraMap_cusp_form_evaluations])
    let Fm : (tEps y.x ⟶ Xo.univ.t.G) →* (tEps z.x ⟶ Xo.univ.t.G) :=
      { toFun := fun v => g ≫ v
        map_one' := by simp
        map_mul' := fun a b => comp_mul g a b }
    refine ⟨fun j => g ≫ u j, fun j => ?_, ?_⟩
    · dsimp only
      rw [Over.comp_left, hu1 j, zu τ j]
      change spMap (dualMap φ.toRingHom) ≫ _ = _
      rw [← Category.assoc, ← Category.assoc, ← FramedBaseChange.spec_comp, ← FramedBaseChange.spec_comp,
        dualMap_comp_epsMul_cusp_form_evaluations]
    · have hprod : (List.ofFn fun j => g ≫ u j).prod = g ≫ (List.ofFn u).prod := by
        have := map_list_prod Fm (List.ofFn u)
        simpa [Fm, List.map_ofFn, Function.comp_def] using this.symm
      rw [hprod, Over.comp_left, hu2]
      all_goals rfl
  · intro i h
    have k0 := hzm i (FramedBaseChange.chart_le pz' hzs i)
    have k1 := hzm' i (FramedBaseChange.chart_le pz' hzs i)
    dsimp only [Reframe.pt] at k1 ⊢
    rw [hg i, map_mul, k0] at k1
    rw [appLE_id]
    simp only [CommRingCat.hom_id, RingHom.id_apply, Units.coe_map, MonoidHom.coe_coe]
    rw [← k1]
    congr 1
    have nat := congrArg (fun q => CommRingCat.Hom.hom q (t none : S))
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom))
    exact (congrArg (fun q => ((fst (Over.mk z.x) Xo.univ.t.G).left.appLE ⊤ ((PPx z.x).U i)
      (fun _ _ => trivial)).hom q) nat).trans (appLE_appLE_eq_of_comp_eq _ _ _ _ hzf _ _ _ _ _ _).symm
end GlobalTheory.ThetaValueWeight
namespace GlobalTheory
end GlobalTheory
end
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory
open ThetaValueWeight
namespace GlobalTheory
theorem _root_.solution : Laws → ChartIndepSt2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)] (nab : NabV Xo c), IsNab Xo c nab → ∀ (S : Type) [CommRing S] [Algebra c.F S] (y y' : FrPt Xo c S) (t : Ix Dw → Sˣ), FrBor t y y' → ∀ (n : ℕ) (a : (E →+* ℂ) × ℕ → ℕ) (P : MvPolynomial (LtN Dw n) c.F), (P ∈ harmA c a n → ∀ (x : Fin n → Dw.La) (v : S), ThValAt Xo c nab y x P v → ThValAt Xo c nab y' x P (wchar (ex Dw a n) t * v)) ∧ (P ∈ HHa Dw.mult n c.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a (τ, i)) → ∀ (w : (Fin n → LevQ Dw l) → c.F) (Λ : GenLat E n) (β : c.F) (N : ℕ) (v : S), ShortValAt Xo c nab w Λ β N P y v → ShortValAt Xo c nab w Λ β N P y' (wchar (ex Dw a n) t * v)) := by
  intro hL hC E _ _ _ H Dw l Xo c _ nab hn S _ _ y y' t hb n a P
  obtain ⟨d₀, rfl⟩ := exists_reframe y y' hb.1
  refine ⟨fun hP x v hv => ?_, fun hP w Λ β N v hv => ?_⟩
  · obtain ⟨S', _, _, φ, z, F, hff, hmap, hvt, hvv⟩ := hv
    have hP' : P ∈ HHa Dw.mult n c.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a (τ, i)) := hP.1
    obtain ⟨z', hz'⟩ := _root_.GlobalTheory.T.exists_framedPoint_baseChange_algHom hL E H Dw l Xo c S S' φ d₀.pt
    obtain ⟨d, rfl⟩ := exists_reframe z z' (hz'.1.trans hmap.1.symm)
    have hb' := frBor_units_map_of_frMap φ d₀ d hb hmap hz'
    refine ⟨S', inferInstance, inferInstance, φ, d.pt,
      fun b => scaleSec Xo.univ.t.G (toΓ S' ((Units.map (φ : S →* S') (t none) : S'ˣ) : S')) (F b),
      hff, hz', fun b => isVtOver_scale _ _ _ (gen_eq d hb') (hvt b), ?_⟩
    rw [map_mul, map_wchar, hvv]
    unfold thExpr
    beta_reduce
    rw [sum_eq hC hn d hb' hP' l.M F]
    ring
  · obtain ⟨S', _, _, φ, z, zz, tp, F, hff, hmap, hz1, hz2, hz3, hz4, hvv⟩ := hv
    obtain ⟨z', hz'⟩ := _root_.GlobalTheory.T.exists_framedPoint_baseChange_algHom hL E H Dw l Xo c S S' φ d₀.pt
    obtain ⟨d, rfl⟩ := exists_reframe z z' (hz'.1.trans hmap.1.symm)
    have hb' := frBor_units_map_of_frMap φ d₀ d hb hmap hz'
    refine ⟨S', inferInstance, inferInstance, φ, d.pt, zz, tp,
      fun q i b => scaleSec Xo.univ.t.G (toΓ S' ((Units.map (φ : S →* S') (t none) : S'ˣ) : S')) (F q i b),
      hff, hz', hz1, hz2, hz3, fun q i b => isUUOver_scale _ _ _ (gen_eq d hb') (hz4 q i b), ?_⟩
    rw [map_mul, map_wchar, hvv]
    simp only [sum_eq hC hn d hb' hP N]
    simp only [← Finset.mul_sum, mul_left_comm (algebraMap c.F S' (w _))]
    rw [← unit_mul_finsum (isUnit_wchar _ _) _]
    ring
end GlobalTheory

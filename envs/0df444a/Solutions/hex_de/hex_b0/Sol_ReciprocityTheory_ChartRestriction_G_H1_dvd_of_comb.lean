-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.dvd_of_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:53:49.256867+00:00
-- url     : https://prove2.me/submissions/6b8f2715-bb4e-4e96-8771-0fa5b4b3102b

import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Theorems.hex_b1.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_mul
import Theorems.hex_52.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_H1_gs_sum
import Theorems.hex_ad.hex_a9.Thm_ReciprocityTheory_ChartRestriction_G_H1_gs_spec
import Theorems.hex_62.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_ext
import Theorems.hex_a9.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_H1_gs_fromSpec
import Theorems.hex_ac.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_v_alg_nonneg
import Theorems.hex_97.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_gs_sum
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_05.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_dvd_of_tensor
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_ee.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_constFn
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
  TensorProduct
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
namespace ReciprocityTheory.ChartRestriction.G.H1
theorem _root_.solution {ϖ : V} (hϖ : Irreducible ϖ) (D : DegPre V) (F : Type) [Field F] [Algebra (FractionRing V) F]
    (v : AddValuation F (WithTop ℚ)) (hv : ValOver ϖ F v) {K : Type} [Fintype K] {φ : K → (D.P.A.left ⟶ D.P.A.left)}
    {ε : K → ℤ} (σ : LB.Sec (LB.LinComb D.P.L φ ε)) {n : ℕ} (τ : Fin n → LB.Sec (LB.LinComb D.P.L φ ε)) (b : Fin n → F)
    (hb : ∀ i, 0 < v (b i)) (h : ∀ (Z : Scheme.{0}) (r : Z ⟶ (DegPre.BF D F).left) (z : Z) (J), Good D.P.L z J →
      sval σ (r ≫ (DegPre.prB D F).left) z J =
        ∑ i, cst (r ≫ (fst (TF (R := V) F) D.P.A).left) z (b i) * sval (τ i) (r ≫ (DegPre.prB D F).left) z J)
    (j : K → D.P.L.ι) (y : D.P.A.left) (hy : y ∈ LB.wchart D.P.L φ j) :
    cst D.P.A.hom y ϖ ∣ gs (𝟙 _) y (LB.wchart D.P.L φ j) (σ.f j) := by
  have := D.P.isAb.smooth
  obtain ⟨U, hU, hyU, le⟩ := exists_isAffineOpen_mem_and_subset hy
  let alg : V →+* Γ(D.P.A.left, U) :=
    (D.P.A.hom.appLE ⊤ U (fun _ _ => trivial)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of V)).inv.hom
  let _ : Algebra V Γ(D.P.A.left, U) := alg.toAlgebra
  let _ : Algebra V F := ((algebraMap (FractionRing V) F).comp (algebraMap V (FractionRing V))).toAlgebra
  have : Module.Flat V Γ(D.P.A.left, U) :=
    (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of V)).inv)).comp
      (D.P.A.hom.flat_appLE (isAffineOpen_top _) hU _)
  have s₀ : hU.fromSpec ≫ D.P.A.hom = spMap alg := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec D.P.A.hom (isAffineOpen_top _) hU (fun _ _ => trivial),
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]; rfl
  let iL : Γ(D.P.A.left, U) →+* Γ(D.P.A.left, U) ⊗[V] F := Algebra.TensorProduct.includeLeftRingHom
  let iR : F →+* Γ(D.P.A.left, U) ⊗[V] F := (Algebra.TensorProduct.includeRight (R := V)).toRingHom
  have sq : spMap iR ≫ (TF (R := V) F).hom = (spMap iL ≫ hU.fromSpec) ≫ D.P.A.hom := by
    rw [Category.assoc, s₀, ← spMap_comp]
    refine ((congrArg (spMap iR ≫ ·) (spMap_comp _ _).symm).trans (spMap_comp _ _).symm).trans (congrArg spMap ?_)
    exact (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap (R := V) (A := Γ(D.P.A.left, U)) (B := F)).symm
  let r : Sp (Γ(D.P.A.left, U) ⊗[V] F) ⟶ (DegPre.BF D F).left := pullback.lift _ _ sq
  have r₁ : r ≫ (fst (TF (R := V) F) D.P.A).left = spMap iR := pullback.lift_fst _ _ _
  have r₂ : r ≫ (DegPre.prB D F).left = spMap iL ≫ hU.fromSpec := pullback.lift_snd _ _ _
  have key : ((D.P.A.left.presheaf.map (homOfLE le).op).hom (σ.f j)) ⊗ₜ[V] (1 : F) =
      ∑ i, ((D.P.A.left.presheaf.map (homOfLE le).op).hom ((τ i).f j)) ⊗ₜ[V] b i := cst_ext fun z => by
    choose J hJ using fun ψ : Sp (Γ(D.P.A.left, U) ⊗[V] F) ⟶ D.P.A.left => exists_chart D.P.isLB (ψ z)
    have e := h _ r z J hJ
    rw [r₁, r₂] at e
    have hm : (spMap iL ≫ hU.fromSpec) z ∈ LB.wchart D.P.L φ j := le (hU.range_fromSpec.le ⟨spMap iL z, rfl⟩)
    have t := fun s : LB.Sec (LB.LinComb D.P.L φ ε) => ((gs_fromSpec hU le (spMap iL) z (s.f j)).trans
      (gs_spec iL z _)).symm.trans (sec_trans s (spMap iL ≫ hU.fromSpec) z hm (Good.mem hJ φ _))
    refine (t σ).trans ((congrArg _ e).trans ?_)
    rw [Finset.mul_sum, cst, map_sum, gs_sum _ z ⊤ trivial]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm]
    refine (congrArg₂ (· * ·) (gs_spec iR z (b i)) (t (τ i)).symm).trans ((cst_mul _ z _ _).symm.trans ?_)
    exact congrArg (cst (𝟙 _) z) ((Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans
      (by rw [_root_.one_mul, _root_.mul_one]; rfl))
  have h1 : 0 < v (algebraMap V F ϖ) := by
    have := hv (algebraMap V (FractionRing V) ϖ) 1 ⟨1, by simp⟩
    exact lt_of_lt_of_eq (by exact_mod_cast (zero_lt_one : (0 : ℚ) < 1)) this.symm
  obtain ⟨g, hg⟩ := dvd_of_tensor hϖ v ((algebraMap (FractionRing V) F).injective.comp (IsFractionRing.injective V _))
    (ReciprocityTheory.ChartRestriction.G.DVR.GC.v_alg_nonneg hϖ hv) h1 b hb _ _ key
  refine ⟨gs (𝟙 _) y U g, (gs_res (𝟙 _) y le hyU _).symm.trans ((congrArg (gs (𝟙 _) y U) hg).trans
    ((gs_mul _ y U hyU _ _).trans (congrArg₂ (· * ·) ?_ rfl)))⟩
  exact (gs_constFn D.P.A.hom U (𝟙 _) y hyU ϖ).trans (by rw [Category.id_comp])
end ReciprocityTheory.ChartRestriction.G.H1

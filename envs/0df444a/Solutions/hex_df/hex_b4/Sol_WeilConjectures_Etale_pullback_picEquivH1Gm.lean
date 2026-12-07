-- Prove2me | solution 1 for WeilConjectures.Etale.pullback_picEquivH1Gm
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:34:39.521252+00:00
-- url     : https://prove2.me/submissions/127aa75d-41e2-41f5-b437-729996618d97

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_e5.hex_4a.Def_WeilConjectures_Curve_PlaceTransport
import Definitions.hex_00.hex_45.Def_WeilConjectures_Etale_CurveCharts
import Definitions.hex_e9.hex_ba.Def_WeilConjectures_Etale_CurveCohomologyHeavy2
import Definitions.hex_bf.hex_52.Def_WeilConjectures_Etale_CurveGm
import Definitions.hex_06.hex_d0.Def_WeilConjectures_Etale_CurveGmHeavy2
import Definitions.hex_b9.hex_ea.Def_WeilConjectures_Etale_CurvePic
import Definitions.hex_60.hex_e6.Def_WeilConjectures_Etale_DivisorD
import Definitions.hex_de.hex_e1.Def_WeilConjectures_Etale_DivisorExact
import Definitions.hex_ba.hex_62.Def_WeilConjectures_Etale_DivisorSequence
import Definitions.hex_bb.hex_d1.Def_WeilConjectures_Etale_DivisorSheafMap
import Definitions.hex_6b.hex_54.Def_WeilConjectures_Etale_DivisorTransport
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_34.hex_a0.Def_WeilConjectures_Etale_GmPushforwardComparison
import Definitions.hex_03.hex_b2.Def_WeilConjectures_Etale_LongExact
import Definitions.hex_33.hex_39.Def_WeilConjectures_Etale_PicTransport
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Theorems.hex_af.hex_8b.Thm_AlgebraicCurve_eq_of_range_stalk_eq
import Theorems.hex_6f.hex_b6.Thm_AlgebraicCurve_exists_closedPoint_range_stalk_eq
import Theorems.hex_6d.hex_ac.Thm_AlgebraicCurve_exists_place_range_stalk_eq
import Theorems.hex_df.hex_0f.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_isDiscreteValuationRing_stalk_of_isClosed
import Theorems.hex_05.hex_be.Thm_WeilConjectures_Etale_divMap_betaD
import Theorems.hex_bf.hex_ac.Thm_WeilConjectures_Etale_divisorEquiv_secT
import Theorems.hex_9e.hex_89.Thm_WeilConjectures_Etale_equivZero_pullbackCoeff
import Theorems.hex_ba.hex_46.Thm_WeilConjectures_Etale_pullbackCoeff_bdry
set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {Y Y' : Scheme.{0}} [IsIntegral Y] [IsIntegral Y'] (θ : Y' ⟶ Y) [IsIso θ]


theorem _root_.WeilConjectures.Etale.incl_betaGpush :
    WeilConjectures.Etale.incl Y ≫ WeilConjectures.Etale.betaGpush θ = WeilConjectures.Etale.betaGm θ ≫ (FiniteFields.Etale.smallEtalePushforward θ).map (WeilConjectures.Etale.incl Y') := by
  ext V s
  apply WeilConjectures.Etale.Gm.unit_injective
  apply Units.ext
  change (WeilConjectures.Etale.genMap θ V.unop).appTop ((pullback.fst V.unop.hom (WeilConjectures.Etale.genericMap Y)).appTop _) =
    (pullback.fst _ (WeilConjectures.Etale.genericMap Y')).appTop ((pullback.fst V.unop.hom θ).appTop _)
  have key : ∀ {A B C : Scheme.{0}} (f₁ : A ⟶ B) (f₂ : B ⟶ C) (x : Γ(C, ⊤)),
      f₁.appTop (f₂.appTop x) = (f₁ ≫ f₂).appTop x := fun f₁ f₂ x ↦ by
    rw [Scheme.Hom.comp_appTop]; rfl
  rw [key, key, WeilConjectures.Etale.genMap_fst]

end WeilConjectures.Etale

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {Y Y' : Scheme.{0}} [IsIntegral Y] [IsIntegral Y'] (θ : Y' ⟶ Y) [IsIso θ]

variable {K K' : Type} [Field K] [Field K'] (c : Y ⟶ Spec (.of K)) (c' : Y' ⟶ Spec (.of K'))
  (ρ : K ≃+* K') (hθc : θ ≫ c = c' ≫ Spec.map (CommRingCat.ofHom ρ.toRingHom))

variable [IsSepClosed K] [IsSepClosed K'] [SmoothOfRelativeDimension 1 c]
  [SmoothOfRelativeDimension 1 c']

variable [IsAlgClosed K] [IsAlgClosed K'] [IsProper c] [IsProper c'] [CompactSpace Y]
  [CompactSpace Y']

lemma _root_.WeilConjectures.Etale.picEquivH1Gm_mk (D : @AlgebraicCurve.Divisor K Y.functionField _ _ (WeilConjectures.Etale.ffAlg c)) :
    letI := WeilConjectures.Etale.ffAlg c
    WeilConjectures.Etale.picEquivH1Gm c (QuotientAddGroup.mk D) =
      WeilConjectures.Etale.boundary (WeilConjectures.Etale.divSeq_shortExact c) (WeilConjectures.Etale.termIsTerminal Y) ((WeilConjectures.Etale.divisorEquiv c).symm D) :=
  rfl

theorem _root_.solution (P : @AlgebraicCurve.Pic K Y.functionField _ _ (WeilConjectures.Etale.ffAlg c)) :
    letI := WeilConjectures.Etale.ffAlg c
    letI := WeilConjectures.Etale.ffAlg c'
    WeilConjectures.Etale.pullbackCoeff θ (WeilConjectures.Etale.betaGm θ) 1 (WeilConjectures.Etale.picEquivH1Gm c P) =
      WeilConjectures.Etale.picEquivH1Gm c' (WeilConjectures.Curve.picTransport ρ (WeilConjectures.Etale.psiFF θ) (WeilConjectures.Etale.psiFF_base θ c c' ρ hθc) P) := by
  letI := WeilConjectures.Etale.ffAlg c
  letI := WeilConjectures.Etale.ffAlg c'
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective P
  rw [WeilConjectures.Curve.picTransport_mk, WeilConjectures.Etale.picEquivH1Gm_mk, WeilConjectures.Etale.picEquivH1Gm_mk]
  set d := (WeilConjectures.Etale.divisorEquiv c).symm D
  have h0 : WeilConjectures.Etale.pullbackCoeff θ (WeilConjectures.Etale.betaD θ c c' ρ hθc) 0
      ((Sheaf.H.equiv₀ (WeilConjectures.Etale.Dq c) (WeilConjectures.Etale.termIsTerminal Y)).symm d) =
      (Sheaf.H.equiv₀ (WeilConjectures.Etale.Dq c') (WeilConjectures.Etale.termIsTerminal Y')).symm (WeilConjectures.Etale.secT θ c c' ρ hθc d) := by
    apply (Sheaf.H.equiv₀ (WeilConjectures.Etale.Dq c') (WeilConjectures.Etale.termIsTerminal Y')).injective
    rw [AddEquiv.apply_symm_apply, WeilConjectures.Etale.equivZero_pullbackCoeff θ (WeilConjectures.Etale.betaD θ c c' ρ hθc) (WeilConjectures.Etale.termIsTerminal Y)
      (WeilConjectures.Etale.termIsTerminal Y') (WeilConjectures.Etale.termU θ), AddEquiv.apply_symm_apply]
    rfl
  have hD : (WeilConjectures.Etale.divisorEquiv c').symm (WeilConjectures.Curve.divTransport ρ (WeilConjectures.Etale.psiFF θ) (WeilConjectures.Etale.psiFF_base θ c c' ρ hθc) D) =
      WeilConjectures.Etale.secT θ c c' ρ hθc d := by
    rw [AddEquiv.symm_apply_eq, WeilConjectures.Etale.divisorEquiv_secT, AddEquiv.apply_symm_apply]
  rw [hD]
  change WeilConjectures.Etale.pullbackCoeff θ (WeilConjectures.Etale.betaGm θ) (0 + 1) (WeilConjectures.Etale.bdry (WeilConjectures.Etale.divSeq_shortExact c) 0
    ((Sheaf.H.equiv₀ (WeilConjectures.Etale.Dq c) (WeilConjectures.Etale.termIsTerminal Y)).symm d)) =
      WeilConjectures.Etale.bdry (WeilConjectures.Etale.divSeq_shortExact c') 0 ((Sheaf.H.equiv₀ (WeilConjectures.Etale.Dq c') (WeilConjectures.Etale.termIsTerminal Y')).symm
        (WeilConjectures.Etale.secT θ c c' ρ hθc d))
  rw [← h0]
  exact WeilConjectures.Etale.pullbackCoeff_bdry θ (WeilConjectures.Etale.divSeq_shortExact c) (WeilConjectures.Etale.divSeq_shortExact c') (WeilConjectures.Etale.betaGm θ)
    (WeilConjectures.Etale.betaGpush θ) (WeilConjectures.Etale.betaD θ c c' ρ hθc) (WeilConjectures.Etale.incl_betaGpush θ) (WeilConjectures.Etale.divMap_betaD θ c c' ρ hθc) 0 _

end WeilConjectures.Etale

end

end

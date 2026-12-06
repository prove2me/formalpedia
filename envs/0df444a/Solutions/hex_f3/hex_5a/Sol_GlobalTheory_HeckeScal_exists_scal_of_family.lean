-- Prove2me | solution 1 for GlobalTheory.HeckeScal.exists_scal_of_family
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:07:00.890645+00:00
-- url     : https://prove2.me/submissions/e8dbd0c0-c158-46c3-92a9-6fdee0119507

import Mathlib
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_48.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeKernelSumEqCardTorsionMulTraceStatement
import Definitions.hex_24.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemKernelOfGeometricFibresReducedBaseStatement
import Definitions.hex_d7.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatioLocalFunctionsGeometricFibreDescendsBaseStatement
import Definitions.hex_b4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FibreSectionGeneratesOfNowhereZero
import Definitions.hex_15.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FibreSectionNowhereZeroOfGenerates
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_80.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRigidifiedThetaIsoBaseChangeStatement
import Definitions.hex_24.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedMulPullbackCommutesBaseChangeStatement
import Definitions.hex_22.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SectionValuePulledBackAlongGroupMapStatement
import Definitions.hex_eb.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslationCommutesCanonicalBaseChangeMapStatement
import Definitions.hex_bf.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalPointThetaGeneratorNeZeroStatement
import Definitions.hex_49.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PulledBackLocalFunctionEqMulOfValuesStatement
import Definitions.hex_c3.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsChartPulledBackFunctionNeZeroOfValueStatement
import Definitions.hex_35.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PullConstantToPointEqRingImageStatement
import Definitions.hex_a9.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsScalarHeckeTraceThetaGeneratorFamily
import Theorems.hex_e5.hex_26.Thm_GlobalTheory_Frames_FramedBaseChange_exists_frMap
import Theorems.hex_82.hex_51.Thm_GlobalTheory_Frames_NonzeroGenerates_pull_mul_iff
import Theorems.hex_7b.hex_03.Thm_GlobalTheory_HeckeEx_exists_isFib
import Theorems.hex_a1.hex_85.Thm_GlobalTheory_HeckeScal_exists_sums
import Theorems.hex_3f.hex_74.Thm_GlobalTheory_HeckeScal_fibre
import Theorems.hex_85.hex_25.Thm_GlobalTheory_T_mem_kernel_of_geometric_fibres_reduced_base
import Theorems.hex_73.hex_7a.Thm_GlobalTheory_T_ratio_localFunctions_geometricFibre_descends_base
import Theorems.hex_5a.hex_45.Thm_GlobalTheory_ThetaTrace_exists_isMulPull
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_ad.hex_b0.Thm_P2M_GlobalTheory_HeckeScal_appLE_to__a544faec33dc
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HkFam GlobalTheory.Frames GlobalTheory.HeckeEx
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori (IsLinHom IsLieImg IsThGen IsHeckeIsog)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HeckeScal
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (P : Ideal (𝓞 E)) (p i n : ℕ) (T : Type) [CommRing T] [IsReduced T] [Algebra c.F T] (y : FrPt Xo c T) (x' : Sp T ⟶ Xo.X) (Ψ : Gx y.x ⟶ Gx x') (σ : Fin n → (Over.mk y.x ⟶ Xo.univ.t.G)) (s₀ : LB.Sec (PPx x')), admitted l P p → IsHeckeFam P p i Ψ → IsListed Ψ σ → SecGen x' s₀ → (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra c.F Ω] (χ : T →ₐ[c.F] Ω) (y₁ : FrPt Xo c Ω) (x₁' : Sp Ω ⟶ Xo.X) (Ψ₁ : Gx y₁.x ⟶ Gx x₁'), FrMap χ y y₁ → IsFib χ.toRingHom Ψ Ψ₁ → ∃ s', IsThGen x₁' s' ∧ IsThetaTrace Xo.univ.t.G Xo.univ.t.PP Ψ₁ p y₁.s s') → ∃ a : T, ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra c.F Ω] (χ : T →ₐ[c.F] Ω) (y₁ : FrPt Xo c Ω) (x₁' : Sp Ω ⟶ Xo.X) (Ψ₁ : Gx y₁.x ⟶ Gx x₁') (s' : LB.Sec (PPx x₁')), FrMap χ y y₁ → IsFib χ.toRingHom Ψ Ψ₁ → IsThGen x₁' s' → IsThetaTrace Xo.univ.t.G Xo.univ.t.PP Ψ₁ p y₁.s s' → SecBC χ.toRingHom a x' x₁' s₀ s' := by
  intro E _ _ _ H Dw l Xo c P p i n T _ _ _ y x' Ψ σ s₀ hadm hfam hlist hgen hex
  have hB : Out.SecBaseChangeSt := GlobalTheory.abelianSchemeLaws_all.1.secBaseChange
  obtain ⟨hlin, -, -, ⟨β, hβ⟩, -⟩ := id hfam
  have hσ : ∀ j, σ j ∈ transKer Xo.univ.t.G Ψ := fun j =>
    GlobalTheory.T.mem_kernel_of_geometric_fibres_reduced_base E H Dw l Xo T y.x x' Ψ (σ j) hlin.1 fun Ω _ _ χ x₁ x₁' Ψ₁ hF => by
      obtain ⟨e, he⟩ := hlist Ω χ x₁ x₁' Ψ₁ hF
      exact ⟨(e j).1, (e j).2, he j⟩
  obtain ⟨s₁, hs₁⟩ := exists_isMulPull p y.s
  obtain ⟨t, t₀, ht⟩ := exists_sums hβ.2.1 hσ s₁ s₀
  have hsm : Smooth (fst (Over.mk y.x) Xo.univ.t.G).left := by
    have := Xo.univ.t.semi.smooth
    show Smooth (pullback.fst y.x Xo.univ.t.G.hom)
    infer_instance
  obtain ⟨a', ha'⟩ := GlobalTheory.T.ratio_localFunctions_geometricFibre_descends_base T (Gx y.x) (fst (Over.mk y.x) Xo.univ.t.G).left _
    (LPow Xo.univ.t.G Xo.univ.t.PP.L ((p : ℤ) ^ 2) (Over.mk y.x)).U t.f t₀.f hsm fun Ω _ _ χ => by
      letI : Algebra c.F Ω := (χ.comp (algebraMap c.F T)).toAlgebra
      let χ' : T →ₐ[c.F] Ω := { χ with commutes' := fun _ => rfl }
      obtain ⟨y₁, hy₁⟩ := GlobalTheory.Frames.FramedBaseChange.exists_frMap hB E H Dw l Xo c T Ω χ' y
      obtain ⟨Ψ₁, hΨ₁⟩ := exists_isFib (Xo := Xo) χ hy₁.1 rfl Ψ hlin.1
      obtain ⟨s', hs'g, hs'⟩ := hex Ω χ' y₁ (spMap χ ≫ x') Ψ₁ hy₁ hΨ₁
      obtain ⟨-, α', -, -, -, hval, j, w, hj, hw, hne⟩ :=
        fibre hadm hfam hlist hgen hβ hs₁ ht χ' y₁ _ Ψ₁ s' hy₁ hΨ₁ hs'g hs'
      exact ⟨_, fun j w h hw => hval w hw j h, j, w, hj, hw, hne⟩
  refine ⟨algebraMap c.F T ((n / Ideal.absNorm P ^ i : ℕ) : c.F)⁻¹ * a', ?_⟩
  intro Ω _ _ _ χ y₁ x₁' Ψ₁ s' hFr hΨ₁ hth htr
  obtain ⟨hm0, α', s₀₁, hbc, hα', hval, j, w, hj, hw, hne⟩ :=
    fibre hadm hfam hlist hgen hβ hs₁ ht χ y₁ x₁' Ψ₁ s' hFr hΨ₁ hth htr
  obtain ⟨pm, pm', hpm, hpm', -, -⟩ := hΨ₁
  have hφ : ∀ u : Ω, (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom.hom (toΓ Ω u) = u := fun u => by
    show ((Scheme.ΓSpecIso (CommRingCat.of Ω)).inv ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom).hom u = u
    rw [Iso.inv_hom_id]; rfl
  have hχa : χ a' = ((n / Ideal.absNorm P ^ i : ℕ) : Ω) * α' := by
    have e1 := congrArg (fun f => (w.appLE _ ⊤ hj).hom f) (ha' j)
    simp only [map_mul] at e1
    rw [appLE_toΓ χ.toRingHom _ _ w hj hw a', hval w hw j hj] at e1
    have e2 := congrArg (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom.hom e1
    simp only [map_mul, hφ] at e2
    have hne' : (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom.hom ((w.appLE _ ⊤ hj).hom (t₀.f j)) ≠ 0 := by
      intro h0
      apply hne
      have := congrArg (Scheme.ΓSpecIso (CommRingCat.of Ω)).inv.hom h0
      rw [map_zero] at this
      rw [← this]
      show _ = ((Scheme.ΓSpecIso (CommRingCat.of Ω)).hom ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).inv).hom _
      rw [Iso.hom_inv_id]; rfl
    exact (mul_right_cancel₀ hne' e2).symm
  have hχ : χ (algebraMap c.F T ((n / Ideal.absNorm P ^ i : ℕ) : c.F)⁻¹ * a') = α' := by
    rw [map_mul, χ.commutes, hχa, ← _root_.mul_assoc, ← map_natCast (algebraMap c.F Ω), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hm0), map_one, _root_.one_mul]
  exact (NonzeroGenerates.pull_mul_iff hpm'.1 hbc).2 fun j => by
    rw [hα' j]
    congr 2
    exact hχ.symm

-- Prove2me | solution 1 for GlobalTheory.HeckeEx.exists_term_of_family
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T01:47:04.774482+00:00
-- url     : https://prove2.me/submissions/3aedb2bb-de01-4221-8fee-ea5c2af32d0b

import Mathlib
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_34.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsHkIsogEtaleUnique
import Definitions.hex_96.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeInFamilies
import Definitions.hex_6a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PointsDetectFrobeniusSections
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRingStatement
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemCuspForms
import Definitions.hex_bd.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTraceEqFinsumGeometricPointsEtaleStatement
import Definitions.hex_6b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFunctionOfSmoothLocalDescentReducedStatement
import Definitions.hex_bc.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteEtaleAlgebraPullbackAffineStatement
import Definitions.hex_1b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivHeckeKernelSchemePointsHeckeKernelsStatement
import Definitions.hex_d7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaLineGeneratorZariskiLocallyStatement
import Definitions.hex_34.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EtaleLinearHomFramedPointEigenbasesStatement
import Definitions.hex_7d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieDividedHomTangentImageBaseChangeStatement
import Definitions.hex_f8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SectionValueAtMultipleOfBaseChangedGeneratorStatement
import Definitions.hex_83.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeKernelValueSumWeightTriangularFrameStatement
import Definitions.hex_29.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FramesDifferByIsometryOfTriangularPeriodsStatement
import Definitions.hex_22.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalIsometryOfTraceSimilitudeSqStatement
import Definitions.hex_68.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeckeIsogenyFamilyPullbackCorrespondenceStatement
import Definitions.hex_e4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEtaleCoverListingHeckeKernelSchemeStatement
import Definitions.hex_55.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCuspSectionsOfDominatedRationalIsometriesStatement
import Definitions.hex_e8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSimilitudeTriangularPeriodsOfHeckePointStatement
import Definitions.hex_0c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyGeneratorRatioLeTraceTermsStatement
import Definitions.hex_1e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsScalarHeckeTraceThetaGeneratorFamilyStatement
import Definitions.hex_ee.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeTransformOfPointLaws
import Theorems.hex_b2.hex_80.Thm_GlobalTheory_HeckeEx_isHeckeIsog_unique
import Theorems.hex_14.hex_8e.Thm_GlobalTheory_HeckeFrCompare_hkPt_iff
import Theorems.hex_e0.hex_5b.Thm_GlobalTheory_T_etale_linear_hom_framed_point_eigenbases
import Theorems.hex_73.hex_aa.Thm_GlobalTheory_T_exists_scalar_heckeTrace_thetaGenerator_family
import Theorems.hex_bd.hex_fe.Thm_GlobalTheory_T_lie_divided_hom_tangent_image_baseChange
import Theorems.hex_b3.hex_6b.Thm_GlobalTheory_T_section_value_at_multiple_of_baseChanged_generator
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HeckeEx
section Sec
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HkFam GlobalTheory.Frames
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori (IsLinHom IsLieImg IsThGen IsHeckeIsog)
open GlobalTheory.IndefiniteRowSideFullHecke.HeckePrimeDetection (TotalAt FunAt)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {P : Ideal (𝓞 E)} {p i : ℕ}
theorem hkPt_along (hA : admitted l P p) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra c.F Ω]
    {y z : FrPt Xo c Ω} {x' : Sp Ω ⟶ Xo.X} {Ψ : Gx y.x ⟶ Gx x'} {C : Subgroup (Over.mk y.x ⟶ Xo.univ.t.G)}
    (hC : Xo.univ.t.HeckeKer (Over.mk y.x) Dw P p i C) (hΨ : IsHeckeIsog p C Ψ) (hz : HkPt p (hkTr Xo c p Ω) y C z) :
    ∃ h : z.x = x', (∀ τ j, IsLieImg p Ψ (y.u τ j) (z.u τ j)) ∧
      IsThetaTrace Xo.univ.t.G Xo.univ.t.PP Ψ p y.s (h ▸ z.s) := by
  obtain ⟨ψ, h₁, h₂, h₃⟩ := (GlobalTheory.HeckeFrCompare.hkPt_iff hA _ y C z).1 hz
  obtain ⟨rfl, e⟩ := isHeckeIsog_unique hA hC h₁ hΨ
  obtain rfl := eq_of_heq e
  rw [hkTr, Equiv.apply_symm_apply] at h₃
  exact ⟨rfl, h₂, h₃⟩
end Sec
end GlobalTheory.HeckeEx
end
end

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
open GlobalTheory GlobalTheory.HeckeEx
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HkFam GlobalTheory.Frames
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori (IsLinHom IsLieImg IsThGen IsHeckeIsog)
open GlobalTheory.IndefiniteRowSideFullHecke.HeckePrimeDetection (TotalAt FunAt)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {P : Ideal (𝓞 E)} {p i : ℕ}
theorem solution (hA : admitted l P p) (hT : TotalAt Xo c P p i)
    {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} {f : Rul Xo c} (hf : f ∈ sec Xo c a n) {T : Type} [CommRing T] [IsReduced T]
    [Algebra c.F T] (y : FrPt Xo c T) {x' : Sp T ⟶ Xo.X} (hx' : x' ≫ Xo.s = sOf c T) {Ψ : Gx y.x ⟶ Gx x'}
    (hΨ : IsHeckeFam P p i Ψ) {m : ℕ} {σ : Fin m → (Over.mk y.x ⟶ Xo.univ.t.G)} (hσ : IsListed Ψ σ)
    {s₀ : LB.Sec (PPx x')} (hs₀ : SecGen x' s₀) :
    ∃ b : T, ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra c.F Ω] (χ : T →ₐ[c.F] Ω) (y₁ : FrPt Xo c Ω)
      (x₁' : Sp Ω ⟶ Xo.X) (Ψ₁ : Gx y₁.x ⟶ Gx x₁') (C : hkKer (Xo := Xo) P p i Ω y₁), FrMap χ y y₁ →
      IsFib χ.toRingHom Ψ Ψ₁ → C.1 = transKer Xo.univ.t.G Ψ₁ → χ b = term P p i f y₁ C := by
  have hp : p ≠ 0 := hA.2.2.1.ne_zero
  obtain ⟨u, hu, he, hb⟩ := GlobalTheory.T.etale_linear_hom_framed_point_eigenbases E H Dw l Xo c T y x' Ψ p hp hΨ.1 hΨ.2.1
  let z₀ : FrPt Xo c T := ⟨x', hx', u, fun τ j => (hu τ j).2.1, he, hb, s₀, hs₀⟩
  obtain ⟨a₀, ha₀⟩ := GlobalTheory.T.exists_scalar_heckeTrace_thetaGenerator_family E H Dw l Xo c P p i m T y x' Ψ σ s₀ hA hΨ hσ hs₀ (fun Ω _ _ _ χ y₁ x₁' Ψ₁ _ hF => by
    obtain ⟨hC, hI⟩ := hΨ.2.2.2.2 Ω _ _ _ Ψ₁ hF
    obtain ⟨z, hz⟩ := hT Ω y₁ ⟨_, hC⟩
    obtain ⟨rfl, -, h⟩ := hkPt_along hA hC hI hz
    exact ⟨z.s, z.gen, h⟩)
  refine ⟨a₀ ^ n * evR Xo c f z₀, fun Ω _ _ _ χ y₁ x₁' Ψ₁ C hy hF hC => ?_⟩
  obtain ⟨-, hI⟩ := hΨ.2.2.2.2 Ω _ _ _ Ψ₁ hF
  have hex := hT Ω y₁ C
  rw [term, hkTerm, dif_pos hex]
  have hz := hex.choose_spec
  generalize hex.choose = z at hz ⊢
  obtain ⟨rfl, h₁, h₂⟩ := hkPt_along hA C.2 (hC ▸ hI) hz
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap c.F Ω).injective
  refine (GlobalTheory.T.section_value_at_multiple_of_baseChanged_generator E H Dw l Xo c a n f hf T Ω χ z₀ z a₀ ?_ (fun τ j => ?_)
    (ha₀ Ω χ y₁ z.x Ψ₁ z.s hy hF z.gen h₂)).symm
  · obtain ⟨_, _, _, h, _⟩ := hF
    exact h.1
  · refine GlobalTheory.T.lie_divided_hom_tangent_image_baseChange E H Dw l Xo T Ω _ _ _ _ _ Ψ Ψ₁ p _ _ _ (Nat.cast_ne_zero.2 hp).isUnit hF (hu τ j) ?_
    rw [← hy.2.1]
    exact h₁ τ j

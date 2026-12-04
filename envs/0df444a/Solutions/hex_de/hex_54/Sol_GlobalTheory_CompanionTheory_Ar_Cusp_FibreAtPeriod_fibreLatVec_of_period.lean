-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.FibreAtPeriod.fibreLatVec_of_period
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:57:06.446738+00:00
-- url     : https://prove2.me/submissions/b0654c40-a290-46a6-bead-b1e9cd1d184e

import Mathlib
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c3.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ThreeLeLevel
import Definitions.hex_17.hex_bd.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUniqueLeftBasisCoordsAdicCompletion
import Definitions.hex_bf.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsDerivAt0CompLinMap
import Definitions.hex_15.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FamilyUniformisationFibreTheta
import Definitions.hex_ef.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolAVPullbackOfIsLocalRing
import Definitions.hex_3c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolUnifReparam
import Definitions.hex_63.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIsoOfSamePeriodMatrixLevel
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VerticalDerivativeInCoordinates
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Definitions.hex_7d.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyPeriodRiemannLattice
import Theorems.hex_5a.hex_26.Thm_GlobalTheory_ArchMetricCompare_carry_isAH
import Theorems.hex_93.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_FibreAtPeriod_exists_reparam_isAH
import Theorems.hex_38.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PerGram_isDerivAt0_of_fibre
import Theorems.hex_95.hex_2f.Thm_GlobalTheory_KeyFam_SamePeriod_hermForm_eq_of_im
import Theorems.hex_e7.hex_49.Thm_GlobalTheory_VerticalDeriv_isDerivAt0_unique
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_03.hex_4b.Thm_GlobalTheory_exists_polAV_pullback_of_isLocalRing
import Theorems.hex_4c.hex_54.Thm_GlobalTheory_familyUnif_fibre_theta
import Theorems.hex_13.hex_43.Thm_GlobalTheory_thetaUnifAV_all
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.FibreAtPeriod

theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Tor.Level H) (Xo : Moduli D l) (σ : KA l →+* ℂ) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (FU : FamilyUnif Xo σ ty) (i : Fin FU.n) (R : RiemLat E g (FU.Di i).La) (P : (FU.Di i).La →+ (Fin g → ℂ)) (h : Matrix (Fin g) (Fin g) ℂ), IsPeriod (FU.Di i) ty P → R.form = (FU.Di i).EF → IsUnit h.det → (∀ x, P x = h *ᵥ R.P x) → ∀ (A₀ : Type) (x : A₀ → Fin g → ℂ) (v : A₀ → (epsAt (FU.u i P) ⟶ Xo.univ.t.G)), (∀ a, IsDerivAt0 (fun z => (FU.ex i P z).left) (h *ᵥ x a) (v a).left) → FibreLatVec Xo.univ.t (FU.u i P) R x v := by
  intro E _ _ _ H D l Xo σ g ty FU i R P h hP hRf hdet hPh A₀ x v hd
  let hl : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ) := h.toLinearEquiv' (h.invertibleOfIsUnitDet hdet)
  have hla : ∀ z, hl z = h *ᵥ z := fun z => by
    show Matrix.toLin' h z = h *ᵥ z
    exact Matrix.toLin'_apply h z
  have hlP : ∀ a, hl (R.P a) = P a := fun a => by rw [hla, hPh]
  have hlP' : ∀ a, hl.symm (P a) = R.P a := fun a => by rw [← hlP, hl.symm_apply_apply]
  obtain ⟨Q, ψ, -, hQ, hQL, -⟩ := GlobalTheory.exists_polAV_pullback_of_isLocalRing E H _ Xo.univ.t Xo.univ.proper
    Xo.univ.ample Xo.univ.ktriv ℂ (FU.u i P)
  obtain ⟨u, H₂, χ, F, hAH, -, d₂, -, hF, hΛ, hE⟩ :=
    GlobalTheory.familyUnif_fibre_theta GlobalTheory.thetaUnifAV_all GlobalTheory.abelianSchemeLaws_all.1.weil E H D l Xo σ g ty FU i P hP
      Q ψ hQ hQL
  obtain ⟨w, hw⟩ := hQL

  have hLB : (Xo.univ.t.PP.L.pull ψ).IsLB := LB.isLB_pull Xo.univ.t.PP.isLB ψ
  let ub : HolUnif Q.A (Xo.univ.t.PP.L.pull ψ) Q.g := GlobalTheory.ArchMetricCompare.carry u Q.isLB hLB hw
  have hAHb : ub.IsAH H₂ χ := GlobalTheory.ArchMetricCompare.carry_isAH Q.isLB hLB hw hAH
  let T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin Q.g → ℂ) := hl.trans F
  have hf : ∀ x y, hermForm R.Hm x y = hermForm H₂ (T x) (T y) := fun x y => by
    have key := GlobalTheory.KeyFam.SamePeriod.hermForm_eq_of_im H₂ F.toLinearMap R.Hm hl.symm.toLinearMap hP.2.2.2.1 (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      have h1 := hE a b
      have h2 := R.im a b
      rw [hRf] at h2
      show (hermForm H₂ (F (P a)) (F (P b))).im = (hermForm R.Hm (hl.symm (P a)) (hl.symm (P b))).im
      rw [hlP', hlP', h1]
      exact h2.symm) (hl x) (hl y)
    show _ = hermForm H₂ (F (hl x)) (F (hl y))
    simpa using key.symm
  obtain ⟨u', χ', hue, huΛ, huAH, hud⟩ := exists_reparam_isAH ub T H₂ R.Hm χ hAHb R.herm hf
  have hex : ∀ q, (u'.ex q).left ≫ ψ = (FU.ex i P (hl q)).left := fun q => by
    rw [hue]
    exact hF (hl q)

  have hB : ∀ (a : 𝓞 E) (p : Fin g → ℂ), hl (R.B a p) = fun k => ty k (a : E) * hl p k := fun a p => by
    let Da : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) :=
      { toFun := fun z k => ty k (a : E) * z k
        map_add' := fun z z' => by
          ext k
          simp [mul_add]
        map_smul' := fun c z => by
          ext k
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }
    let N : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) :=
      hl.toLinearMap.comp ((R.B a).comp hl.symm.toLinearMap) - Da
    have hN : N.restrictScalars ℝ = 0 := LinearMap.ext_on hP.2.2.2.1 (by
      rintro _ ⟨y, rfl⟩
      show hl (R.B a (hl.symm (P y))) - (fun k => ty k (a : E) * P y k) = 0
      rw [hlP', ← R.act, hlP, sub_eq_zero]
      exact funext (hP.1 a y))
    have h0 : N (hl p) = 0 := congrArg (fun f => f (hl p)) hN
    have h1 : hl (R.B a (hl.symm (hl p))) - (fun k => ty k (a : E) * hl p k) = 0 := h0
    rw [hl.symm_apply_apply] at h1
    exact sub_eq_zero.1 h1
  refine ⟨Q.A, inferInstance, ψ, u', χ', hQ, huAH, fun a p => ?_, fun y y' hy => ?_, fun p => ?_, fun a => ?_⟩
  · rw [hex, hB, FU.ex_lin i P hP a (hl p), Over.comp_left, ← Category.assoc, hex]
  · exact hP.2.1 (by rw [hPh, hPh, hy])
  · rw [huΛ]
    show F (hl p) ∈ u.Λ ↔ _
    rw [hΛ]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, hl.injective (by rw [hlP, hy])⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, (hlP y).symm⟩
  · have hd' : IsDerivAt0 (fun z => (FU.ex i P z).left) (hl (x a)) (v a).left := by
      rw [hla]
      exact hd a
    obtain ⟨t, ⟨h₁, h₂⟩, -⟩ := d₂ (F (hl (x a)))
    refine ⟨t, GlobalTheory.VerticalDeriv.isDerivAt0_unique
      (Flat.PerGram.isDerivAt0_of_fibre ψ u F.toLinearMap hF h₁ h₂) hd', hud (x a) t h₂⟩

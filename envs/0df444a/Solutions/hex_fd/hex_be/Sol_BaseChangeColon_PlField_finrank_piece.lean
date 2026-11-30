-- Prove2me | solution 1 for BaseChangeColon.PlField.finrank_piece
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:05:08.293658+00:00
-- url     : https://prove2.me/submissions/70a6eda5-7ffa-4307-92bd-061f68c6a358

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_4f.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PEventualValueFacts
import Definitions.hex_a0.hex_0b.Def_Development_WeilBound_CoreStatements_IdealCycleValues_IntNumLComapBaseExtension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open BaseChangeColon BaseChangeColon.PlField
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  {F F' : Type} [Field F] [Field F'] [Algebra F F'] (V' : Ideal (MRing ι F'))
variable {V'}
omit [Fintype K]
namespace BaseChangeColon.PlField
theorem _root_.solution {m : K → ℕ}
    (h : ∀ q : MRing ι F', IsMultiHomog q m →
      ∃ p : MRing ι F, IsMultiHomog p m ∧ q - MvPolynomial.map (algebraMap F F') p ∈ V') :
    Module.finrank F (gradedPiece (V'.comap (MvPolynomial.map (algebraMap F F'))) m) =
      Module.finrank F F' * Module.finrank F' (gradedPiece V' m) := by
  set V := V'.comap (MvPolynomial.map (algebraMap F F')) with hVdef
  have hφ : ∀ p : MRing ι F, mapAlgHom (Algebra.ofId F F') p = MvPolynomial.map (algebraMap F F') p :=
    fun p => rfl
  let ψ : (MRing ι F ⧸ V) →ₐ[F] (MRing ι F' ⧸ V') :=
    Ideal.Quotient.liftₐ V ((Ideal.Quotient.mkₐ F V').comp (mapAlgHom (Algebra.ofId F F')))
      (fun p hp => Ideal.Quotient.eq_zero_iff_mem.2 hp)
  have hψ : ∀ p, ψ (Ideal.Quotient.mk V p) =
      Ideal.Quotient.mk V' (MvPolynomial.map (algebraMap F F') p) := fun p => rfl
  have hinj : Function.Injective ψ.toLinearMap := by
    refine (injective_iff_map_eq_zero ψ).2 fun x hx => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hψ, Ideal.Quotient.eq_zero_iff_mem] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.2 hx
  have hmap : (gradedPiece V m).map ψ.toLinearMap = (gradedPiece V' m).restrictScalars F := by
    ext x
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨MvPolynomial.map (algebraMap F F') p, ?_, (hψ p).symm⟩
      intro d hd
      refine hp fun h0 => hd ?_
      rw [coeff_map, h0, map_zero]
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, hp, hV⟩ := h q hq
      refine ⟨Ideal.Quotient.mk V p, ⟨p, hp, rfl⟩, ?_⟩
      exact (hψ p).trans (Ideal.Quotient.eq.2 hV).symm
  rw [(Submodule.equivMapOfInjective _ hinj (gradedPiece V m)).finrank_eq, hmap,
    Module.finrank_mul_finrank]
  exact ((Submodule.restrictScalarsEquiv F F' _ (gradedPiece V' m)).restrictScalars F).finrank_eq
end BaseChangeColon.PlField

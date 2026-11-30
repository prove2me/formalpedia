-- Prove2me | solution 1 for PositivityTheory.Xgn.SequenceProjection.proj_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:44:55.826572+00:00
-- url     : https://prove2.me/submissions/15fcc1d4-23c6-4f4d-87e6-cb9705220675

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_af.hex_10.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SequenceDifferentialsExist
import Definitions.hex_3a.hex_26.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SequenceProjectionExists
import Theorems.hex_3b.hex_13.Thm_PositivityTheory_Xgn_SequenceProjection_isLoc
import Theorems.hex_15.hex_ec.Thm_PositivityTheory_Xgn_SequenceProjection_proj_transfer
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SequenceProjection
variable {R Ω : Type} [CommRing R] [Field Ω] [Algebra R Ω]
  {V : Type} [AddCommGroup V] [Module Ω V] [Module R V] [IsScalarTower R Ω V]
namespace PositivityTheory.Xgn.SequenceProjection
theorem _root_.solution [IsNoetherianRing R] (hinj : Function.Injective (algebraMap R Ω)) (M : Submodule R V) (hM : M.FG)
    (H : ∀ (𝔮 : Ideal R) [𝔮.IsPrime], Module.Projective (locAt Ω 𝔮) (Submodule.span (locAt Ω 𝔮) (M : Set V))) :
    Module.Projective R M := by
  haveI : Module.Finite R M := Module.Finite.iff_fg.2 hM
  haveI : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  refine Module.projective_of_localization_maximal fun P hP => ?_
  haveI : IsLocalization.AtPrime (locAt Ω P) P := isLoc hinj P
  haveI : IsLocalizedModule P.primeCompl (LinearMap.id : V →ₗ[R] V) :=
    isLocalizedModule_id P.primeCompl V (locAt Ω P)
  refine proj_transfer P.primeCompl (Rp := locAt Ω P) (M.toLocalized' (locAt Ω P) P.primeCompl LinearMap.id) ?_
  have h := H P
  have e : Submodule.span (locAt Ω P) (M : Set V) = M.localized' (locAt Ω P) P.primeCompl LinearMap.id := by
    rw [Submodule.localized'_eq_span]; simp
  rw [e] at h
  exact h
end PositivityTheory.Xgn.SequenceProjection

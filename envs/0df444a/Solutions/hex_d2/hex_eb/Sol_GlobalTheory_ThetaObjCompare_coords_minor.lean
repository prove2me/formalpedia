-- Prove2me | solution 1 for GlobalTheory.ThetaObjCompare.coords_minor
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:42:59.216645+00:00
-- url     : https://prove2.me/submissions/1e3b0e71-cf33-460e-ae44-300ef1ed20d1

import Mathlib
import Definitions.hex_7e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NotMemBasicOpenOfGeom
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_a4.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIdealOfLocally
import Definitions.hex_94.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChange
import Definitions.hex_a7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnit
import Definitions.hex_75.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasTh
import Definitions.hex_57.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaPointsVanishingIdealRadicalHomogeneous
import Definitions.hex_25.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoordsExistsUnit
import Theorems.hex_64.hex_cf.Thm_GlobalTheory_ProjPoint_awayLift_mk_mul
import Theorems.hex_57.hex_15.Thm_GlobalTheory_ProjPoint_ofHom_preimage_basicOpen
import Theorems.hex_d2.hex_40.Thm_GlobalTheory_ThetaObjCompare_hasCoords_iff
import Theorems.hex_29.hex_21.Thm_GlobalTheory_ThetaObjCompare_spMap_injective
import Theorems.hex_d5.hex_79.Thm_P2M_GlobalTheory_ProjPoint_ofHom_eq_away__d7d4db5ef24f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.ZM GlobalTheory.IndefiniteRowSideFullHecke.ThetaCosetLabels
noncomputable section
open GlobalTheory GlobalTheory.ThetaObjCompare
attribute [local instance] MvPolynomial.gradedAlgebra
open MvPolynomial HomogeneousIdeal
variable {σ B R R' : Type} [CommRing B] [CommRing R] [CommRing R'] {y : Sp R ⟶ PJ σ B} {β : B →+* R} {v w : σ → R}
theorem solution (h : HasCoords y β v) (h' : HasCoords y β w) {i : σ} (hi : IsUnit (v i)) (a c : σ) :
    v a * w c = v c * w a := by
  replace h := hasCoords_iff.1 h
  obtain ⟨h, rfl⟩ := h
  obtain ⟨h', e⟩ := hasCoords_iff.1 h'
  have hX : X i ∈ homogeneousSubmodule σ B 1 := isHomogeneous_X B i
  have hi₁ : IsUnit (eval₂Hom β v (X i)) := by simpa using hi
  have hi₂ : IsUnit (eval₂Hom β w (X i)) := by
    have := ProjPoint.ofHom_preimage_basicOpen _ _ h' one_pos hX
    rw [← e, ProjPoint.ofHom_preimage_basicOpen _ _ h one_pos hX] at this
    rw [← Ideal.span_singleton_eq_top, ← PrimeSpectrum.zeroLocus_empty_iff_eq_top, PrimeSpectrum.zeroLocus_span,
      ← Set.compl_univ_iff, ← PrimeSpectrum.basicOpen_eq_zeroLocus_compl, ← this,
      PrimeSpectrum.basicOpen_eq_zeroLocus_compl, Set.compl_univ_iff, ← PrimeSpectrum.zeroLocus_span,
      PrimeSpectrum.zeroLocus_empty_iff_eq_top, Ideal.span_singleton_eq_top]
    exact hi₁
  rw [ProjPoint.ofHom_eq_awayι _ _ h one_pos hX hi₁, ProjPoint.ofHom_eq_awayι _ _ h' one_pos hX hi₂, cancel_mono] at e
  have e' := spMap_injective e
  have k₁ := fun a => ProjPoint.awayLift_mk_mul (homogeneousSubmodule σ B) _ hi₁ hX 1 (X a) (isHomogeneous_X B a)
  have k₂ := fun a => ProjPoint.awayLift_mk_mul (homogeneousSubmodule σ B) _ hi₂ hX 1 (X a) (isHomogeneous_X B a)
  simp only [← e', pow_one, eval₂Hom_X'] at k₁ k₂
  rw [← k₁ a, ← k₁ c, ← k₂ a, ← k₂ c]; ring

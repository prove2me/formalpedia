-- Prove2me | solution 1 for GlobalTheory.TrEll.BaseChg.torEmb_map
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:06:58.922532+00:00
-- url     : https://prove2.me/submissions/aa9aff69-c03a-41b1-8185-08a5881801df

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_af.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianIsometryBaseChange
import Definitions.hex_d2.hex_28.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_EllipticPartTestData
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
section Poly
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (r : ℕ)
variable {σ r} (P : PPol σ r)
variable (k : Type) [CommRing k] [Algebra F k]
variable {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {P k J}
private theorem portHelper5c0e768b8c63 (φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)) (z y : k ⊗[F] Fld P) :
    mulMat φ z *ᵥ φ y = φ (z * y) := by
  change LinearMap.toMatrix' (φ.conj (LinearMap.mul _ _ z)) *ᵥ φ y = _
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  simp [LinearEquiv.conj_apply]
end Poly
end GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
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
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEll GlobalTheory.TrEll.BaseChg
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ} (P : PPol σ r)
variable {k k' : Type} [CommRing k] [Algebra F k] [CommRing k'] [Algebra F k'] (ψ : k →ₐ[F] k') {n : ℕ}

theorem solution {J : Matrix (Fin n) (Fin n) E} {x : k ⊗[F] Fld P} {x' : k' ⊗[F] Fld P}
    {φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)} (h : IsIsom P k J x φ)
    {φ' : (k' ⊗[F] Fld P) ≃ₗ[k' ⊗[F] E] (Fin n → k' ⊗[F] E)} (h' : IsIsom P k' J x' φ')
    (hφ' : ∀ y, φ' (mapL P ψ y) = fun i => mapE ψ (φ y i)) (t : Tor P k) :
    torEmb h' (mapH (star' P) (one₁ P) ψ t) = mapH σ J ψ (torEmb h t) := by
  classical
  have ht : (torUnit (mapH (star' P) (one₁ P) ψ t)).1 = mapL P ψ (torUnit t).1 := by
    change Matrix.det ((mapH (star' P) (one₁ P) ψ t).1 : Matrix (Fin 1) (Fin 1) (k' ⊗[F] Fld P)) =
      (mapL P ψ : k ⊗[F] Fld P →+* k' ⊗[F] Fld P) (Matrix.det (t.1 : Matrix (Fin 1) (Fin 1) (k ⊗[F] Fld P)))
    rw [RingHom.map_det]; rfl
  apply Subtype.ext; apply Units.ext
  show mulMat φ' (torUnit (mapH (star' P) (one₁ P) ψ t)).1 = (mulMat φ (torUnit t).1).map (mapE ψ).toRingHom
  refine Matrix.ext_of_mulVec_single fun j => ?_
  have hs : (Pi.single j 1 : Fin n → k' ⊗[F] E) = fun i => mapE ψ (φ (φ.symm (Pi.single j 1)) i) := by
    funext i
    rw [LinearEquiv.apply_symm_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Pi.single_apply, hij]
  rw [hs, ← hφ', GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots.portHelper5c0e768b8c63, ht, ← map_mul, hφ']
  funext i
  rw [← GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots.portHelper5c0e768b8c63 φ, LinearEquiv.apply_symm_apply]
  rw [hφ', LinearEquiv.apply_symm_apply]
  exact RingHom.map_mulVec (mapE (E := E) ψ).toRingHom (mulMat φ (torUnit t).1) (Pi.single j 1) i

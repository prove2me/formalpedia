-- Prove2me | solution 1 for GlobalTheory.TrEll.BaseChg.exists_natural
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:56:43.065485+00:00
-- url     : https://prove2.me/submissions/cb246d4f-ec47-481b-804e-2f5add0e9bcd

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_af.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianIsometryBaseChange
import Theorems.hex_fe.hex_e7.Thm_GlobalTheory_TrEll_BaseChg_coordE_apply
import Theorems.hex_21.hex_ff.Thm_GlobalTheory_TrEll_BaseChg_coordF_map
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
theorem solution (φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)) :
    ∃ φ' : (k' ⊗[F] Fld P) ≃ₗ[k' ⊗[F] E] (Fin n → k' ⊗[F] E),
      ∀ y, φ' (mapL P ψ y) = fun i => mapE ψ (φ y i) := by
  classical
  let ρ := (coordE P k).symm ≪≫ₗ φ
  let A := LinearMap.toMatrix' ρ.toLinearMap
  let B := LinearMap.toMatrix' ρ.symm.toLinearMap
  have hAB : A * B = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1; ext v; simp
  have hBA : B * A = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1; ext v; simp
  let f : k ⊗[F] E →+* k' ⊗[F] E := (mapE ψ).toRingHom
  have hAB' : A.map f * B.map f = 1 := by
    rw [← Matrix.map_mul, hAB, Matrix.map_one _ (map_zero f) (map_one f)]
  have hBA' : B.map f * A.map f = 1 := by
    rw [← Matrix.map_mul, hBA, Matrix.map_one _ (map_zero f) (map_one f)]
  let ρ' : (Fin (dimL P) → k' ⊗[F] E) ≃ₗ[k' ⊗[F] E] (Fin n → k' ⊗[F] E) :=
    LinearEquiv.ofLinear (Matrix.toLin' (A.map f)) (Matrix.toLin' (B.map f))
      (by rw [← Matrix.toLin'_mul, hAB', Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hBA', Matrix.toLin'_one])
  have hA : ∀ v, A *ᵥ v = ρ v := fun v => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
  refine ⟨coordE P k' ≪≫ₗ ρ', fun y => ?_⟩
  funext i
  show (A.map f *ᵥ coordE P k' (mapL P ψ y)) i = _
  rw [coordE_apply, coordF_map]
  have := RingHom.map_mulVec f A (coordF P k y) i
  rw [hA] at this
  refine this.symm.trans ?_
  show f (φ ((coordE P k).symm (coordE P k y)) i) = _
  rw [LinearEquiv.symm_apply_apply]; rfl

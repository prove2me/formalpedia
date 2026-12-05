-- Prove2me | solution 1 for GlobalTheory.TrEll.eq_of_unitary
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:14:16.159892+00:00
-- url     : https://prove2.me/submissions/babf926d-d2ad-470a-95ca-79b66d1f37f9

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_b6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormClassesIffConjUnitaryTorusEllipticElements
import Theorems.hex_07.hex_6a.Thm_GlobalTheory_TrEll_hform_mulVec_of_unitary
import Theorems.hex_8b.hex_52.Thm_GlobalTheory_TrEll_trBase_perfect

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
open GlobalTheory GlobalTheory.TrEll
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r n : ℕ} {P : PPol σ r}
  {k : Type} [CommRing k] [Algebra F k]
variable {J : Matrix (Fin n) (Fin n) E}
theorem solution [NumberField E] {x x' : k ⊗[F] Fld P} {φ φ' : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)}
    (h : IsIsom P k J x φ) (h' : IsIsom P k J x' φ') (G : Matrix (Fin n) (Fin n) (k ⊗[F] E))
    (hu : Formalism.UG.cT (sigR k σ) G * JR k J * G = JR k J) (c : k ⊗[F] Fld P)
    (hc : ∀ y, G *ᵥ φ y = φ' (c * y)) : x = x' * c * sigR k (star' P) c := by
  refine sub_eq_zero.1 (trBase_perfect _ fun y => ?_)
  have e : hx P k x y 1 = hx P k x' (c * y) (c * 1) := by
    rw [← h, ← hform_mulVec_of_unitary _ _ _ hu, hc, hc, h']
  simp only [hx, mul_one, map_one] at e
  rw [sub_mul, map_sub, e, sub_eq_zero]
  congr 1
  ring

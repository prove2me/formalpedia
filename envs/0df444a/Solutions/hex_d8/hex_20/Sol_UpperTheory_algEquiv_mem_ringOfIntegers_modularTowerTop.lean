-- Prove2me | solution 1 for UpperTheory.algEquiv_mem_ringOfIntegers_modularTowerTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:57:05.778217+00:00
-- url     : https://prove2.me/submissions/e4a3fe39-2897-47db-89db-8393ecf6509a

import Definitions.hex_fa.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsPrimitiveRootTopZeta
import Definitions.hex_ae.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KmapSubMemOfASet
import Definitions.hex_aa.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_AlgEquivMemRingOfIntegersModularTowerTop
import Theorems.hex_23.hex_fe.Thm_GlobalTheory_K4_jK_mem_mdl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 Polynomial
attribute [local instance] algMdl algPoly algRat
private theorem integral_map_of_base_integral {R L : Type*} [CommRing R] [CommRing L] [Algebra R L] (t : L →+* L)
    (h : ∀ r : R, IsIntegral R (t (algebraMap R L r))) {x : L} (hx : IsIntegral R x) : IsIntegral R (t x) := by
  obtain ⟨p, hp, h0⟩ := hx
  let g : R →+* integralClosure R L :=
    (t.comp (algebraMap R L)).codRestrict (integralClosure R L).toSubring h
  have h1 : IsIntegral (integralClosure R L) (t x) := by
    refine ⟨p.map g, hp.map g, ?_⟩
    rw [Polynomial.eval₂_map]
    have e : (algebraMap (integralClosure R L) L).comp g = t.comp (algebraMap R L) := RingHom.ext fun _ => rfl
    rw [e, ← Polynomial.hom_eval₂, h0, map_zero]
  exact isIntegral_trans _ h1
private theorem isIntegral_map_algebraic {Ω R L : Type*} [Field Ω] [Algebra ℚ Ω] [CommRing R] [Field L] [Algebra R L]
    (i : ℚ →+* R) (s : Ω →+* L) {c : Ω} (hc : IsIntegral ℚ c) : IsIntegral R (s c) := by
  obtain ⟨p, hpm, hp⟩ := hc
  refine ⟨p.map i, hpm.map i, ?_⟩
  rw [eval₂_map, RingHom.ext_rat ((algebraMap R L).comp i) (s.comp (algebraMap ℚ Ω)), ← Polynomial.hom_eval₂, hp, map_zero]
end

set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 Polynomial
attribute [local instance] algMdl algPoly algRat
namespace UpperTheory
theorem _root_.solution :
    ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) (M : ℕ) (τ : topL X M ≃ₐ[topF X M] topL X M) (x : topL X M), x ∈ FunctionField.ringOfIntegers Ω (topL X M) → τ x ∈ FunctionField.ringOfIntegers Ω (topL X M) := by
  intro Ω _ _ _ ε X M τ x hx
  set jL : topL X M := algebraMap (Polynomial Ω) (topL X M) Polynomial.X with hjL
  have hjτ : τ jL = jL := by
    have h0 := τ.commutes ⟨X.jK, jK_mem_mdl X _ _⟩
    have e : algebraMap (topF X M) (topL X M) ⟨X.jK, jK_mem_mdl X _ _⟩ = jL := by
      apply Subtype.ext
      change X.jK = ((jPoly X _ Polynomial.X : _) : X.K)
      rw [coe_jPoly, aeval_X]
    rwa [e] at h0
  refine integral_map_of_base_integral (R := Polynomial Ω) τ.toRingEquiv.toRingHom ?_ hx
  intro P
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add]
    exact hp.add hq
  | monomial n c =>
    have e : algebraMap (Polynomial Ω) (topL X M) (monomial n c) =
        algebraMap (Polynomial Ω) (topL X M) (C c) * jL ^ n := by
      rw [hjL, ← map_pow, ← map_mul, C_mul_X_pow_eq_monomial]
    rw [e, map_mul, map_pow]
    refine IsIntegral.mul ?_ (IsIntegral.pow ?_ n)
    · exact isIntegral_map_algebraic (algebraMap ℚ (Polynomial Ω))
        ((τ.toRingEquiv.toRingHom).comp ((algebraMap (Polynomial Ω) (topL X M)).comp Polynomial.C))
        (Algebra.IsIntegral.isIntegral c)
    · change IsIntegral _ (τ jL)
      rw [hjτ]
      exact isIntegral_algebraMap
end UpperTheory

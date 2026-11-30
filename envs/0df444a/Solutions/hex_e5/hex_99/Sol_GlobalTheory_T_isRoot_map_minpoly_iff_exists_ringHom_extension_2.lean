-- Prove2me | solution 2 for GlobalTheory.T.isRoot_map_minpoly_iff_exists_ringHom_extension
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:48:34.295372+00:00
-- url     : https://prove2.me/submissions/6462eceb-8137-4c8e-8a82-8b6260f410df

import Definitions.hex_83.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRootMapMinpolyIffExistsRingHomExtension
import Definitions.hex_4f.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRootMapMinpolyIffExistsRingHomExtensionStatement
import Mathlib
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000 in
theorem _root_.solution : ∀ (A B : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [Algebra A B] [Algebra.IsIntegral A B], Function.Injective (algebraMap A B) → ∀ (g : B) (φ : A →+* ℂ) (z : ℂ), ((minpoly A g).map φ).IsRoot z ↔ ∃ x : B →+* ℂ, x.comp (algebraMap A B) = φ ∧ x g = z  := by
  intro A B _ _ _ _ _ _ _ hinj g φ z
  have hg : IsIntegral A g := Algebra.IsIntegral.isIntegral g
  constructor
  · intro hz
    haveI : Module.IsTorsionFree A B := by
      rw [Module.isTorsionFree_iff_algebraMap_injective]; exact hinj
    let S := Algebra.adjoin A ({g} : Set B)
    let e := minpoly.equivAdjoin (R := A) hg
    have hz' : (minpoly A g).eval₂ φ z = 0 := by
      rw [← Polynomial.eval_map]; exact hz
    let f0 : AdjoinRoot (minpoly A g) →+* ℂ := AdjoinRoot.lift φ z hz'
    let f : S →+* ℂ := f0.comp e.symm.toAlgHom.toRingHom
    have fA : ∀ a : A, f (algebraMap A S a) = φ a := by
      intro a
      change f0 (e.symm (algebraMap A S a)) = φ a
      rw [AlgEquiv.commutes]
      exact AdjoinRoot.lift_of hz'
    have fg : f ⟨g, Algebra.self_mem_adjoin_singleton A g⟩ = z := by
      change f0 (e.symm _) = z
      have : e.symm ⟨g, Algebra.self_mem_adjoin_singleton A g⟩ = AdjoinRoot.root (minpoly A g) := by
        rw [AlgEquiv.symm_apply_eq]
        apply Subtype.ext
        simp [e, minpoly.coe_equivAdjoin]
      rw [this]
      exact AdjoinRoot.lift_root hz'
    haveI : Algebra.IsIntegral S B := ⟨fun b => (Algebra.IsIntegral.isIntegral (R := A) b).tower_top⟩
    let P : Ideal S := RingHom.ker f
    haveI : P.IsPrime := RingHom.ker_isPrime f
    obtain ⟨Q, _, hQp, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := B) P (⊥ : Ideal B) (by
      intro s hs
      have : (s : B) = 0 := hs
      have : s = 0 := Subtype.ext this
      rw [this]; exact P.zero_mem)
    haveI := hQp
    haveI : Q.LiesOver P := ⟨hQ.symm⟩
    let fb : (S ⧸ P) →+* ℂ := Ideal.Quotient.lift P f (fun a ha => ha)
    have fbinj : Function.Injective fb := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
    letI : Algebra (S ⧸ P) ℂ := fb.toAlgebra
    haveI : Module.IsTorsionFree (S ⧸ P) ℂ := by
      rw [Module.isTorsionFree_iff_algebraMap_injective]; exact fbinj
    haveI : Module.IsTorsionFree (S ⧸ P) (B ⧸ Q) := by
      rw [Module.isTorsionFree_iff_algebraMap_injective]
      exact FaithfulSMul.algebraMap_injective _ _
    haveI : Algebra.IsIntegral (S ⧸ P) (B ⧸ Q) := Ideal.Quotient.algebra_isIntegral_of_liesOver Q P
    haveI : IsDomain (S ⧸ P) := Ideal.Quotient.isDomain P
    haveI : Algebra.IsAlgebraic (S ⧸ P) (B ⧸ Q) := Algebra.IsIntegral.isAlgebraic
    let L : (B ⧸ Q) →ₐ[S ⧸ P] ℂ := IsAlgClosed.lift
    let x : B →+* ℂ := L.toRingHom.comp (Ideal.Quotient.mk Q)
    have xS : ∀ s : S, x s = f s := by
      intro s
      change L (algebraMap (S ⧸ P) (B ⧸ Q) (Ideal.Quotient.mk P s)) = f s
      rw [L.commutes]; rfl
    refine ⟨x, ?_, ?_⟩
    · ext a
      change x (algebraMap A B a) = φ a
      rw [← fA, ← xS]; rfl
    · rw [← fg, ← xS]
  · rintro ⟨x, hx, rfl⟩
    rw [← hx, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]

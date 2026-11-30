-- Prove2me | solution 1 for GlobalTheory.quadAlg_isField_or_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:29:31.498198+00:00
-- url     : https://prove2.me/submissions/18b59194-f942-4f1b-bccf-f743a6968794

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_16.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermHyperbolic
import Definitions.hex_7f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuadBaseChangeIsFieldOrSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct Matrix
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {K A : Type} [Field K] [CommRing A] [Algebra K A] [Nontrivial A]
    (h2 : (2 : K) ≠ 0) (τ : A →+* A) (hτ : ∀ k, τ (algebraMap K A k) = algebraMap K A k)
    (δ : A) (d : K) (hd : d ≠ 0) (hδ : δ * δ = algebraMap K A d) (hs : τ δ = -δ)
    (hsp : ∀ x : A, ∃ a b : K, x = algebraMap K A a + algebraMap K A b * δ) :
    IsField A ∨ ∃ φ : A ≃+* K × K, ∀ x, φ (τ x) = (φ x).swap := by
  by_cases hsq : ∃ s : K, d = s * s
  · right
    obtain ⟨s, rfl⟩ := hsq
    have hs0 : s ≠ 0 := fun h => hd (by simp [h])
    set e : A := algebraMap K A (2⁻¹) + algebraMap K A (2⁻¹ * s⁻¹) * δ with he
    have h1 : algebraMap K A (2⁻¹) * 2 = 1 := by
      rw [show (2 : A) = algebraMap K A 2 from (map_ofNat _ 2).symm, ← map_mul,
        inv_mul_cancel₀ h2, map_one]
    have h3 : algebraMap K A (s⁻¹) * algebraMap K A s = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hs0, map_one]
    rw [map_mul] at hδ he
    have hee : e * e = e := by
      rw [he]
      generalize algebraMap K A (2⁻¹) = p at *
      generalize algebraMap K A (s⁻¹) = q at *
      generalize algebraMap K A s = t at *
      linear_combination (p + p * q * δ) * h1 + p ^ 2 * q ^ 2 * hδ + p ^ 2 * (q * t + 1) * h3
    have hτe : τ e = 1 - e := by
      rw [he]
      simp only [map_add, map_mul, hτ, hs]
      linear_combination h1
    have hτe' : τ (1 - e) = e := by
      rw [map_sub, map_one, hτe]; ring
    have hδe : δ = algebraMap K A s * e + algebraMap K A (-s) * (1 - e) := by
      rw [he, map_neg]
      generalize algebraMap K A (2⁻¹) = p at *
      generalize algebraMap K A (s⁻¹) = q at *
      generalize algebraMap K A s = t at *
      linear_combination (-t - t * q * δ) * h1 - δ * h3
    have he0 : e ≠ 0 := by
      intro h
      rw [h] at hτe
      simp at hτe
    have he1 : 1 - e ≠ 0 := by
      intro h
      rw [h, map_zero] at hτe'
      exact he0 hτe'.symm
    let ψ : K × K →+* A :=
      { toFun := fun x => algebraMap K A x.1 * e + algebraMap K A x.2 * (1 - e)
        map_one' := by simp
        map_zero' := by simp
        map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
        map_mul' := by
          intro x y
          simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
          generalize algebraMap K A x.1 = a
          generalize algebraMap K A x.2 = b
          generalize algebraMap K A y.1 = c
          generalize algebraMap K A y.2 = f
          linear_combination (-(a - b) * (c - f)) * hee }
    have hψ : ∀ x, ψ x = algebraMap K A x.1 * e + algebraMap K A x.2 * (1 - e) := fun _ => rfl
    have hinj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      rw [hψ] at hx
      have ha : algebraMap K A x.1 * e = 0 := by
        linear_combination e * hx - (algebraMap K A x.1 - algebraMap K A x.2) * hee
      have hb : algebraMap K A x.2 * (1 - e) = 0 := by
        linear_combination hx - ha
      rw [← Algebra.smul_def, smul_eq_zero] at ha hb
      exact Prod.ext (ha.resolve_right he0) (hb.resolve_right he1)
    have hsurj : Function.Surjective ψ := by
      intro x
      obtain ⟨a, b, rfl⟩ := hsp x
      refine ⟨(a + b * s, a - b * s), ?_⟩
      rw [hψ]
      simp only [map_add, map_sub, map_mul]
      rw [map_neg] at hδe
      linear_combination (-algebraMap K A b) * hδe
    refine ⟨(RingEquiv.ofBijective ψ ⟨hinj, hsurj⟩).symm, fun x => ?_⟩
    obtain ⟨y, rfl⟩ := (RingEquiv.ofBijective ψ ⟨hinj, hsurj⟩).surjective x
    rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_eq]
    change τ (ψ y) = ψ y.swap
    simp only [hψ, map_add, map_mul, hτ, hτe, hτe', Prod.fst_swap,
      Prod.snd_swap]
    ring
  · left
    refine ⟨exists_pair_ne A, mul_comm, fun {x} hx => ?_⟩
    obtain ⟨a, b, rfl⟩ := hsp x
    have hn : a * a - d * (b * b) ≠ 0 := by
      intro h
      by_cases hb : b = 0
      · subst hb
        have : a = 0 := by simpa using h
        subst this
        simp at hx
      · refine hsq ⟨a / b, ?_⟩
        field_simp
        linear_combination -h
    refine ⟨(algebraMap K A a - algebraMap K A b * δ) * algebraMap K A (a * a - d * (b * b))⁻¹, ?_⟩
    have h4 : algebraMap K A (a * a - d * (b * b)) * algebraMap K A (a * a - d * (b * b))⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hn, map_one]
    generalize algebraMap K A (a * a - d * (b * b))⁻¹ = u at *
    simp only [map_sub, map_mul] at h4
    linear_combination h4 - (algebraMap K A b) ^ 2 * u * hδ
end GlobalTheory

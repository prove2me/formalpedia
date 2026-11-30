-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.casselman_shalika
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:56:56.229411+00:00
-- url     : https://prove2.me/submissions/851798c9-b44c-4628-805e-f7a3c6f891c7

import Mathlib
import Definitions.hex_11.hex_bb.Def_GroundTheory_AutomorphicForms_MacdonaldSpherical
import Definitions.hex_72.hex_51.Def_GroundTheory_AutomorphicForms_MacdonaldNormalization
import Definitions.hex_7f.hex_1d.Def_GroundTheory_AutomorphicForms_MacdonaldFormula
import Theorems.hex_90.hex_45.Thm_GroundTheory_Automorphic_Spherical_halfModulus_mul_recursion
import Theorems.hex_c8.hex_5a.Thm_GroundTheory_Automorphic_Spherical_evalAt_esymmL_self_ne_zero
import Theorems.hex_bf.hex_2b.Thm_GroundTheory_Automorphic_Spherical_schur_zero
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_98.hex_cb.Thm_GroundTheory_Automorphic_Spherical_eq_zero_of_not_antitone
import Theorems.hex_b8.hex_65.Thm_GroundTheory_Automorphic_Spherical_eq_zero_of_recursion
import Theorems.hex_0f.hex_3a.Thm_GroundTheory_Automorphic_Spherical_esymmL_mul_schur
import Theorems.hex_90.hex_2d.Thm_GroundTheory_Automorphic_Spherical_exists_ascent
import Theorems.hex_15.hex_28.Thm_GroundTheory_Automorphic_Spherical_kappa_pos
import Theorems.hex_e1.hex_93.Thm_GroundTheory_Automorphic_Spherical_lamS_apply
import Theorems.hex_0b.hex_6c.Thm_GroundTheory_Automorphic_Spherical_psiN_eq_one_of_mem
import Theorems.hex_52.hex_a7.Thm_GroundTheory_Automorphic_Spherical_recursion_of_integral_eq
import Theorems.hex_2b.hex_7b.Thm_GroundTheory_Automorphic_Spherical_schur_eq_zero_of_ascent
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Finset
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (ψ₀ : AddChar F ℂ) (hψ₀ : ∀ x ∈ 𝒪[F], ψ₀ x = 1)
    (hψ₁ : ∃ x : F, (GLnLocal.uniformizer F : F) * x ∈ 𝒪[F] ∧ ψ₀ x ≠ 1) (z : Fin n → ℂˣ)
    {W : GL (Fin n) F → ℂ}
    (hWN : ∀ u ∈ unipotent F n, ∀ g, W (u * g) = Whittaker.psiN ψ₀ u * W g)
    (hWK : ∀ g, ∀ k ∈ integralGL F n, W (g * k) = W g)
    (heig : ∀ (h : SphericalHecke μ (F := F) (n := n)) (g : GL (Fin n) F),
      ∫ x, (h : HeckeAlgebra μ) x * W (g * x) ∂μ = evalAt z (satakeTransform μ h) * W g)
    (l : Fin n → ℤ) :
    W (torusPow F n l) = if Antitone l then W 1 * halfModulus F l * evalAt z (schur l) else 0 := by
  split_ifs with hl
  swap
  · exact eq_zero_of_not_antitone hψ₁ hWN hWK hl
  have hN : ∀ u ∈ unipotent F n ⊓ integralGL F n, ∀ g, W (u * g) = W g := by
    intro u hu g
    rw [hWN u hu.1, psiN_eq_one_of_mem hψ₀ hu, one_mul]
  set f : (Fin n → ℤ) → ℂ := fun m =>
    W (torusPow F n m) - W 1 * (halfModulus F m * evalAt z (schur m)) with hf
  have key := eq_zero_of_recursion (fun S => (kappa F S : ℝ)) (fun S => by exact_mod_cast kappa_pos S)
    (fun r => sqrtQ F ^ (r * (n - r)) * evalAt z (esymmL n r))
    (by
      rw [Nat.sub_self, mul_zero, pow_zero, one_mul]
      exact evalAt_esymmL_self_ne_zero z)
    f
    (by
      intro m hm r hr
      have h1 := recursion_of_integral_eq (μ := μ) z hWK hN hm hr (heig _ _)
      have h2 := halfModulus_mul_recursion (F := F) schur (fun r l => esymmL_mul_schur r l) z hr m
      simp only [hf, Complex.ofReal_natCast]
      calc _ = sqrtQ F ^ (r * (n - r)) * evalAt z (esymmL n r) * W (torusPow F n m) -
            W 1 * (sqrtQ F ^ (r * (n - r)) * evalAt z (esymmL n r) *
              (halfModulus F m * evalAt z (schur m))) := by ring
        _ = _ := by
          rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun S _ => by ring)
    (by
      intro m hm S
      by_cases hant : Antitone (m + lamS S)
      · exact Or.inr ⟨1, by simpa using hant, by simp⟩
      · left
        obtain ⟨i, j, hij, hmij, hiS, hjS⟩ := exists_ascent hm hant
        have hasc : (m + lamS S) j = (m + lamS S) i + 1 := by
          simp only [Pi.add_apply, lamS_apply, hiS, hjS, if_true, if_false, hmij]
          ring
        simp only [hf]
        rw [eq_zero_of_not_antitone hψ₁ hWN hWK hant, schur_eq_zero_of_ascent hij hasc, map_zero,
          mul_zero, mul_zero, sub_zero])
    (by simp only [hf, torusPow_zero, halfModulus_zero, schur_zero, map_one, mul_one, sub_self])
  have := key l hl
  simp only [hf] at this
  rw [mul_assoc]
  exact sub_eq_zero.1 this
end GroundTheory.Automorphic.Spherical

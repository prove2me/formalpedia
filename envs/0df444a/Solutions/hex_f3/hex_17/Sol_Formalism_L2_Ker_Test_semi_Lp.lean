-- Prove2me | solution 1 for Formalism.L2.Ker.Test.semi_Lp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T19:27:07.383252+00:00
-- url     : https://prove2.me/submissions/c5763e94-1a62-47f7-aaee-e811cee813c0

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Ker.Test
theorem solution {p : ℝ} (hp : p ≠ 0) : IsSemiChar H1 (Lp p) α1 := by
  have h_Test_exp_pi_int : (k : ℤ) → Complex.exp ((Real.pi : ℂ) * Complex.I * (k : ℂ)) = 1 ∨ Complex.exp ((Real.pi : ℂ) * Complex.I * (k : ℂ)) = -1 :=
    fun k => by
      have h : Complex.exp ((Real.pi : ℂ) * Complex.I * (k : ℂ)) = (-1 : ℂ) ^ k := by
        rw [mul_comm, Complex.exp_int_mul, Complex.exp_pi_mul_I]
      rw [h]
      rcases Int.even_or_odd k with hk | hk
      · left; exact hk.neg_one_zpow
      · right; exact hk.neg_one_zpow
  have h_Test_standard_hermitian_apply : (z w : ℂ) → H1 z w = z * (starRingEnd ℂ) w :=
    fun z w => rfl
  have h_Test_alternating_form_standard_hermitian : (x y : ℂ) → altE H1 x y = x.im * y.re - x.re * y.im :=
    fun x y => by
      simp only [altE, h_Test_standard_hermitian_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  refine ⟨?_, ?_⟩
  · rintro x ⟨⟨m, hm⟩, n, hn⟩
    have h : ((x.re * x.im : ℝ) : ℂ) = ((m * n : ℤ) : ℂ) := by
      have : x.re * x.im = ((m * n : ℤ) : ℝ) := by rw [hm, hn]; push_cast; field_simp
      rw [this]; push_cast; ring
    simp only [α1]; rw [h]; exact h_Test_exp_pi_int _
  · rintro x ⟨⟨m, hm⟩, -⟩ y ⟨-, n', hn'⟩
    have key : x.re * y.im = ((m * n' : ℤ) : ℝ) := by rw [hm, hn']; push_cast; field_simp
    have key' : (x.re : ℂ) * (y.im : ℂ) = ((m * n' : ℤ) : ℂ) := by exact_mod_cast key
    simp only [α1]
    rw [← Complex.exp_add, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨m * n', ?_⟩
    rw [h_Test_alternating_form_standard_hermitian, Complex.add_re, Complex.add_im]
    push_cast at key' ⊢
    linear_combination (2 * (Real.pi : ℂ) * Complex.I) * key'

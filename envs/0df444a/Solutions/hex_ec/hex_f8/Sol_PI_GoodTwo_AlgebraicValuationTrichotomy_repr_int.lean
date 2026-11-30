-- Prove2me | solution 1 for PI.GoodTwo.AlgebraicValuationTrichotomy.repr_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:02:58.88997+00:00
-- url     : https://prove2.me/submissions/5ec0ac4d-5bba-4a66-89f3-f97684e88218

import Mathlib
import Definitions.hex_59.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_RatIntOfIntegral
import Theorems.hex_df.hex_fd.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_sqfree_rat
import Theorems.hex_a6.hex_8a.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_rat_int_of_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.GoodTwo PI.GoodTwo.AlgebraicValuationTrichotomy
open NumberField QuadraticAlgebra
variable (m : ℕ) [Fact (∀ r : ℚ, r ^ 2 ≠ -(m : ℚ) + 1 * r)]
namespace PI.GoodTwo.AlgebraicValuationTrichotomy
theorem _root_.solution (d : ℕ) (hd : Squarefree d) (hdm : d + 1 = 4 * m) (z : Kq m)
    (hz : IsIntegral ℤ z) : ∃ x y : ℤ, z = ⟨x, y⟩ := by
  obtain ⟨a, b⟩ := z
  have hstar : IsIntegral ℤ (star (⟨a, b⟩ : Kq m)) := hz.map (starRingEnd (Kq m)).toIntAlgHom
  have hinj : Function.Injective (algebraMap ℚ (Kq m)) := (algebraMap ℚ (Kq m)).injective
  have ht : IsIntegral ℤ (2 * a + b) := by
    have h := hz.add hstar
    have e : (⟨a, b⟩ : Kq m) + star ⟨a, b⟩ = algebraMap ℚ (Kq m) (2 * a + b) := by
      ext <;> simp [QuadraticAlgebra.star_mk] <;> ring_nf
    rw [e] at h
    exact (isIntegral_algebraMap_iff hinj).1 h
  have hn : IsIntegral ℤ (a ^ 2 + a * b + m * b ^ 2) := by
    have h := hz.mul hstar
    have e : (⟨a, b⟩ : Kq m) * star ⟨a, b⟩ = algebraMap ℚ (Kq m) (a ^ 2 + a * b + m * b ^ 2) := by
      rw [QuadraticAlgebra.mul_star]
      simp only [← map_mul, ← map_add, ← map_sub]
      congr 1
      ring
    rw [e] at h
    exact (isIntegral_algebraMap_iff hinj).1 h
  obtain ⟨T, hT⟩ := rat_int_of_integral _ ht
  obtain ⟨N, hN⟩ := rat_int_of_integral _ hn
  have hd' : (d : ℚ) = 4 * m - 1 := by
    have h1 : (d : ℚ) + 1 = 4 * m := by exact_mod_cast hdm
    linarith
  obtain ⟨B, hB⟩ := sqfree_rat d hd b (4 * N - T ^ 2) (by
    push_cast
    rw [← hT, ← hN, hd']
    ring)
  have hZ : (4 * N : ℤ) = T ^ 2 + (4 * m - 1) * B ^ 2 := by
    have h1 : ((4 * N : ℤ) : ℚ) = ((T ^ 2 + (4 * m - 1) * B ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [← hT, ← hN, hB]
      ring
    exact_mod_cast h1
  have hev : Even ((T - B) * (T + B)) := ⟨2 * (N - m * B ^ 2), by linear_combination (-1 : ℤ) * hZ⟩
  have hevTB : Even (T - B) := by
    rcases Int.even_mul.1 hev with h | h
    · exact h
    · have e : T - B = (T + B) - 2 * B := by ring
      rw [e]
      exact h.sub (even_two_mul B)
  obtain ⟨k, hk⟩ := hevTB
  refine ⟨k, B, ?_⟩
  have ha : a = k := by
    have h1 : (T : ℚ) - B = k + k := by exact_mod_cast hk
    rw [← hT, hB] at h1
    linarith
  rw [ha, hB]
end PI.GoodTwo.AlgebraicValuationTrichotomy

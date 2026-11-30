-- Prove2me | solution 1 for GlobalTheory.FlagHook.abs_iterate_pderiv_detE_rho_div_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:08:10.466367+00:00
-- url     : https://prove2.me/submissions/ec44a8e7-b625-41c1-a2fe-f824137fcd82

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_99.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeDerivativeRatioBound
import Theorems.hex_b7.hex_4b.Thm_GlobalTheory_FlagHook_iterate_pderiv_C_mul
import Theorems.hex_69.hex_b5.Thm_GlobalTheory_FlagHook_abs_eval_iterate_pderiv_prod_le
import Theorems.hex_ac.hex_f0.Thm_GlobalTheory_FlagHook_detE_rho_eq_C_mul_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHook
namespace GlobalTheory.FlagHook
theorem _root_.solution (N n : ℕ) (v : Fin N → ℝ) (i : Fin N) (g : ℝ)
    (hg : 0 < g) (_hv : ∀ a b, a ≠ b → v a ≠ v b) (hs : ∀ a, a ≠ i → g ≤ |v i - v a|) :
    |eval v ((pderiv i)^[n] (detE (rho N))) / eval v (detE (rho N))| ≤ ((N : ℝ) / g) ^ n := by
  obtain ⟨c, hc⟩ := detE_rho_eq_C_mul_prod N
  have key := abs_eval_iterate_pderiv_prod_le (κ := (_ : Fin N) × Fin N) i v
    (fun p => X p.2 - X p.1)
    (fun p => (if p.2 = i then 1 else 0) - (if p.1 = i then 1 else 0))
    (fun p => ((if p.2 = i then 1 else 0) + (if p.1 = i then 1 else 0)) / g) ((N : ℝ) / g)
    (by
      rintro ⟨a, b⟩
      simp only [map_sub, pderiv_X, Pi.single_apply]
      split_ifs <;> simp)
    n ((univ : Finset (Fin N)).sigma (fun a => Ioi a))
    (by intro p _; split_ifs <;> positivity)
    (by
      rintro ⟨a, b⟩ hp
      have hab : a < b := by simpa using hp
      simp only [map_sub, eval_X]
      by_cases hb : b = i
      · have ha : a ≠ i := hb ▸ hab.ne
        have := hs a ha
        simp only [hb, ha, if_true, if_false, sub_zero, add_zero, abs_one]
        rw [div_mul_eq_mul_div, one_mul, one_le_div hg]
        exact this
      · by_cases ha : a = i
        · have := hs b hb
          simp only [hb, ha, if_true, if_false, zero_sub, zero_add, abs_neg, abs_one]
          rw [div_mul_eq_mul_div, one_mul, one_le_div hg, abs_sub_comm]
          exact this
        · simp [ha, hb])
    (by
      rw [← sum_div]
      refine div_le_div_of_nonneg_right ?_ hg.le
      rw [sum_sigma]
      simp only [sum_add_distrib]
      have h1 : ∑ a : Fin N, ∑ b ∈ Ioi a, (if b = i then (1 : ℝ) else 0) = (i : ℕ) := by
        simp only [sum_ite_eq', mem_Ioi]
        rw [sum_boole]
        have : (univ.filter fun a : Fin N => a < i) = Iio i := by ext; simp
        rw [this, Fin.card_Iio]
      have h2 : ∑ a : Fin N, ∑ _b ∈ Ioi a, (if a = i then (1 : ℝ) else 0) = ((N - 1 - i : ℕ) : ℝ) := by
        rw [sum_eq_single i (by intro a _ ha; simp [ha]) (by simp)]
        simp
      rw [h1, h2]
      have := i.2
      exact_mod_cast (by omega : (i : ℕ) + (N - 1 - i) ≤ N))
  rw [abs_div]
  refine div_le_of_le_mul₀ (abs_nonneg _) (by positivity) ?_
  rw [hc, iterate_pderiv_C_mul, map_mul, map_mul, abs_mul, abs_mul]
  calc _ ≤ |eval v (C c)| * (((N : ℝ) / g) ^ n * _) :=
        mul_le_mul_of_nonneg_left key (abs_nonneg _)
    _ = _ := by ring
end GlobalTheory.FlagHook

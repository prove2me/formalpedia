-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MajSum.summable_lattice_majorant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:59:05.857517+00:00
-- url     : https://prove2.me/submissions/28945abf-251c-4ed2-91f4-43e4549c0de3

import Mathlib
import Definitions.hex_d6.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableLatticeWeightThree
import Theorems.hex_b2.hex_b6.Thm_GlobalTheory_CompanionTheory_MajSum_summable_one_add_abs_rpow
import Theorems.hex_5d.hex_3d.Thm_GlobalTheory_CompanionTheory_MajSum_term_le
import Theorems.hex_24.hex_cc.Thm_GlobalTheory_CompanionTheory_MajSum_exists_int_of_den_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajSum
namespace GlobalTheory.CompanionTheory.MajSum
theorem _root_.solution :
    ∀ M : ℕ, 0 < M → Summable (fun p : ℚ × ℚ × ℚ =>
      if ((M : ℚ) * p.1).den = 1 ∧ ((M : ℚ) * p.2.1).den = 1 ∧ ((M : ℚ) * p.2.2).den = 1 then
        ((1 + |(p.1 : ℝ)| + |(p.2.1 : ℝ)|) ^ 3 * (1 + |(p.2.2 : ℝ)|) ^ 2)⁻¹ else (0 : ℝ)) := by
  intro M hM
  have hM0 : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  let g : ℤ × ℤ × ℤ → ℚ × ℚ × ℚ :=
    fun t => ((t.1 : ℚ) / M, (t.2.1 : ℚ) / M, (t.2.2 : ℚ) / M)
  have hdiv : ∀ a b : ℤ, (a : ℚ) / M = (b : ℚ) / M → a = b := by
    intro a b hab
    have : (a : ℚ) = b := by
      field_simp at hab
      exact hab
    exact_mod_cast this
  have hg : Function.Injective g := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [hdiv _ _ h1, hdiv _ _ h2, hdiv _ _ h3]
  have hden : ∀ a : ℤ, ((M : ℚ) * ((a : ℚ) / M)).den = 1 := by
    intro a
    rw [mul_div_cancel₀ _ hM0]
    exact Rat.den_intCast a
  refine (hg.summable_iff ?_).1 ?_
  · rintro ⟨p, q, r⟩ hx
    refine if_neg ?_
    rintro ⟨h1, h2, h3⟩
    obtain ⟨a, rfl⟩ := exists_int_of_den_eq_one hM h1
    obtain ⟨b, rfl⟩ := exists_int_of_den_eq_one hM h2
    obtain ⟨c, rfl⟩ := exists_int_of_den_eq_one hM h3
    exact hx ⟨(a, b, c), rfl⟩
  · have hA := summable_one_add_abs_rpow (s := 3 / 2) (by norm_num)
    have hC := summable_one_add_abs_rpow (s := 2) (by norm_num)
    have hnA : 0 ≤ fun m : ℤ => ((1 + |(m : ℝ)|) ^ (3 / 2 : ℝ))⁻¹ := fun m => by
      positivity
    have hnC : 0 ≤ fun m : ℤ => ((1 + |(m : ℝ)|) ^ (2 : ℝ))⁻¹ := fun m => by
      positivity
    have hBC := hA.mul_of_nonneg hC hnA hnC
    have hnBC : 0 ≤ fun t : ℤ × ℤ =>
        ((1 + |(t.1 : ℝ)|) ^ (3 / 2 : ℝ))⁻¹ * ((1 + |(t.2 : ℝ)|) ^ (2 : ℝ))⁻¹ := fun t => by
      positivity
    have hABC := (hA.mul_of_nonneg hBC hnA hnBC).mul_left ((M : ℝ) ^ 5)
    refine Summable.of_nonneg_of_le ?_ ?_ hABC
    · rintro ⟨a, b, c⟩
      simp only [Function.comp, g]
      split_ifs <;> positivity
    · rintro ⟨a, b, c⟩
      simp only [Function.comp, g]
      rw [if_pos ⟨hden a, hden b, hden c⟩]
      have hcast : ∀ u : ℤ, |(((u : ℚ) / M : ℚ) : ℝ)| = |(u : ℝ)| / M := by
        intro u
        push_cast
        rw [abs_div, Nat.abs_cast]
      rw [hcast a, hcast b, hcast c]
      exact term_le (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) hMR
end GlobalTheory.CompanionTheory.MajSum

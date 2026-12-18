-- Prove2me | solution 1 for StochGameMemory.corollary_1_big_match_pure_liminf
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:43:30.606662+00:00
-- url     : https://prove2.me/submissions/961298b3-1274-4858-9b1d-bf62d71e6d08

import Mathlib
import Theorems.hex_df.hex_ae.Thm_StochGameMemory_theorem_2_big_match_finite_public_memory_worthless

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace StochGameMemory
namespace BMC

theorem exists_liminf_le {k : ℕ} (hk : 0 < k) (g : Fin k → ℕ → ℝ) (δ : ℝ)
    (h : limsup (fun n : ℕ => (((1 / (k : ℝ)) * ∑ i, g i n : ℝ) : EReal)) atTop ≤ (δ : EReal)) :
    ∃ i, liminf (fun n : ℕ => ((g i n : ℝ) : EReal)) atTop ≤ (δ : EReal) := by
  by_contra hcon
  push Not at hcon
  have hb : ∀ i, ∃ x : ℝ, δ < x ∧ ∀ᶠ n in atTop, x < g i n := by
    intro i
    obtain ⟨x, hx1, hx2⟩ := EReal.lt_iff_exists_real_btwn.mp (hcon i)
    refine ⟨x, EReal.coe_lt_coe_iff.mp hx1, ?_⟩
    filter_upwards [eventually_lt_of_lt_liminf hx2] with n hn
    exact EReal.coe_lt_coe_iff.mp hn
  choose b hb1 hb2 using hb
  have hall : ∀ᶠ n in atTop, ∀ i, b i < g i n := eventually_all.mpr hb2
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  set B : ℝ := (1 / (k : ℝ)) * ∑ i, b i with hB
  have hBδ : δ < B := by
    have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, mem_univ _⟩
    have : ∑ _i : Fin k, δ < ∑ i, b i := Finset.sum_lt_sum_of_nonempty hne fun i _ => hb1 i
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [hB, one_div, ← div_eq_inv_mul, lt_div_iff₀ hkr]; linarith
  have hlow : (B : EReal) ≤ liminf (fun n : ℕ => (((1 / (k : ℝ)) * ∑ i, g i n : ℝ) : EReal)) atTop := by
    apply Filter.le_liminf_of_le (by isBoundedDefault)
    filter_upwards [hall] with n hn
    apply EReal.coe_le_coe_iff.mpr
    rw [hB]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact sum_le_sum fun i _ => (hn i).le
  have := (hlow.trans liminf_le_limsup).trans h
  exact absurd (EReal.coe_le_coe_iff.mp this) (not_le.mpr hBδ)

end BMC
end StochGameMemory

open StochGameMemory

theorem solution
    (M : ℕ) (m₁ : Fin M) (σm : MemoryProcess BMState BMAct (Fin 2) (Fin M))
    (δ : ℝ) (hδ : 0 < δ) (σα : MemStrategy BMState BMAct (Fin M)) :
    ∃ τ : PureMemStrategy M,
      liminf (fun n : ℕ => ((bmGamma m₁ σm σα τ.toP2 n : ℝ) : EReal)) atTop ≤ (δ : EReal) := by
  obtain ⟨-, k, hk, τs, h⟩ :=
    theorem_2_big_match_finite_public_memory_worthless M m₁ σm δ hδ σα
  obtain ⟨i, hi⟩ := BMC.exists_liminf_le hk (fun i n => bmGamma m₁ σm σα (τs i).toP2 n) δ h
  exact ⟨τs i, hi⟩

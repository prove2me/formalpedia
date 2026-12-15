-- Prove2me | solution 1 for SpecBeyondKW.corollary_4_10
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:38:21.40739+00:00
-- url     : https://prove2.me/submissions/a6a0132b-6fe4-4c2a-9686-53fbe8d5bc2f

import Mathlib
import Definitions.hex_79.hex_ec.Def_SpecBeyondKW_Tomography
import Definitions.hex_78.hex_64.Def_SpecBeyondKW_RelErr
import Theorems.hex_8f.hex_39.Thm_SpecBeyondKW_theorem_4_8

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW.Cor410

open SpecBeyondKW

lemma expect_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (w : Fin d → ℂ) :
    expect (A - B) w = expect A w - expect B w := by
  simp [expect, sub_mulVec, dotProduct_sub]

lemma expect_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) (w : Fin d → ℂ) :
    0 ≤ expect A w := by
  have h := hA.dotProduct_mulVec_nonneg w
  exact (Complex.nonneg_iff.mp h).1

/-- From `E ≤ C √(δ(a + δ))`, `a ≤ m + E`, `0 ≤ m`, `0 ≤ δ`: `E ≤ C √(C² + 2) √(δ(m + δ))`. -/
lemma real_step (C E a m δ : ℝ) (hC : 0 ≤ C) (hE0 : 0 ≤ E) (ha : 0 ≤ a) (hm : 0 ≤ m)
    (hδ : 0 ≤ δ) (hE : E ≤ C * Real.sqrt (δ * (a + δ))) (ham : a ≤ m + E) :
    E ≤ C * Real.sqrt (C ^ 2 + 2) * Real.sqrt (δ * (m + δ)) := by
  set K := C * Real.sqrt (C ^ 2 + 2) with hKdef
  set s := Real.sqrt (δ * (m + δ)) with hsdef
  have hK0 : 0 ≤ K := mul_nonneg hC (Real.sqrt_nonneg _)
  have hK2 : K ^ 2 = C ^ 2 * (C ^ 2 + 2) := by
    rw [hKdef, mul_pow, Real.sq_sqrt (by positivity)]
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = δ * (m + δ) := Real.sq_sqrt (by positivity)
  have hδs : δ ≤ s := by
    rw [hsdef]; apply Real.le_sqrt_of_sq_le; nlinarith
  have hKC : C ^ 2 ≤ K := by nlinarith
  have hKC1 : K ≤ C ^ 2 + 1 := by nlinarith
  have hE2 : E ^ 2 ≤ C ^ 2 * (δ * (a + δ)) := by
    have h1 : E ^ 2 ≤ (C * Real.sqrt (δ * (a + δ))) ^ 2 := pow_le_pow_left₀ hE0 hE 2
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at h1
  have hE2' : E ^ 2 ≤ C ^ 2 * s ^ 2 + C ^ 2 * s * E := by
    have h1 := mul_le_mul_of_nonneg_left ham (mul_nonneg (sq_nonneg C) hδ)
    have h2 := mul_le_mul_of_nonneg_left hδs (mul_nonneg (sq_nonneg C) hE0)
    rw [hs2]; nlinarith
  by_contra hlt
  rw [not_le] at hlt
  have h1 : 0 < E - K * s := by linarith
  have h2 : 0 < E + K * s - C ^ 2 * s := by nlinarith
  have h3 : 0 ≤ K ^ 2 * s ^ 2 - C ^ 2 * K * s ^ 2 - C ^ 2 * s ^ 2 := by
    have : K ^ 2 - C ^ 2 * K - C ^ 2 = C ^ 2 * (C ^ 2 + 1 - K) := by rw [hK2]; ring
    have h4 : 0 ≤ K ^ 2 - C ^ 2 * K - C ^ 2 := by rw [this]; nlinarith [sq_nonneg C]
    nlinarith [sq_nonneg s]
  nlinarith [mul_pos h1 h2]

end SpecBeyondKW.Cor410

open SpecBeyondKW MixedCloning.Optimal SpecBeyondKW.Cor410 in
theorem solution (d r n : ℕ) (hn : 0 < n) (hrd : r ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (ψ₀ : Fin d × Fin r → ℂ) (hψ₀ : IsPurification ρ ψ₀) :
    mixJoint d r n ψ₀ {p | ∀ w : Fin d → ℂ, IsUnitVec w →
      |expect (mixEst n p.2 - ρ) w| ≤ 432 * Real.sqrt (432 ^ 2 + 2) *
        Real.sqrt ((d / n : ℝ) * (max (expect (mixEst n p.2) w) 0 + d / n))} ≥
      ENNReal.ofReal 0.99 := by
  refine le_trans (SpecBeyondKW.theorem_4_8 d r n hn hrd ρ hρ ψ₀ hψ₀) (measure_mono ?_)
  intro p hp w hw
  have h := hp w hw
  have ha := expect_nonneg hρ.1 w
  rw [expect_sub] at h ⊢
  refine real_step 432 _ (expect ρ w) _ (d / n) (by norm_num) (abs_nonneg _) ha
    (le_max_right _ _) (by positivity) h ?_
  have := le_max_left (expect (mixEst n p.2) w) 0
  have := neg_abs_le (expect (mixEst n p.2) w - expect ρ w)
  linarith

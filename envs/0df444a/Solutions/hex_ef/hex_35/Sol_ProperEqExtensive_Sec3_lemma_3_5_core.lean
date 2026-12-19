-- Prove2me | solution 1 for ProperEqExtensive.Sec3.lemma_3_5_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:24:00.093001+00:00
-- url     : https://prove2.me/submissions/2c7697c0-1f32-45cf-ae0b-08623168074f

import Mathlib
import Definitions.hex_c3.hex_60.Def_ProperEqExtensive_Poly

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

lemma wz_sum {d : ℕ} {ι : Type} [Fintype ι] (w : Fin d → ℤ) (s : ι → Fin (d + 1) → ℝ)
    (lam : ι → ℝ) : wz w (∑ j, lam j • s j) = ∑ j, lam j * wz w (s j) := by
  unfold wz
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  ring

theorem lemma_3_5_core' {d : ℕ} {ι : Type} [Fintype ι] (w : Fin d → ℤ)
    (s : ι → Fin (d + 1) → ℝ) (hs : ∀ j, s j ∈ partX w) (lam : ι → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hsum : ∑ j, lam j = 1)
    (x : Fin (d + 1) → ℝ) (hx : x = ∑ j, lam j • s j) (i0 : ι) (hwz : wz w (s i0) ≤ 0)
    (ε : ℝ) (hε : ε < 1 / 2) (ht : x 0 ≤ ε * lam i0) :
    (1 - 2 * ε) * lam i0 ≤ 1 - wz w x - 2 * x 0 := by
  have h1 : 1 - wz w x = ∑ j, lam j * (1 - wz w (s j)) := by
    rw [hx, wz_sum]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum]
  have hterm : ∀ j, 0 ≤ lam j * (1 - wz w (s j)) := by
    intro j
    apply mul_nonneg (hlam j)
    obtain ⟨h0, _, _, h3⟩ := hs j
    linarith
  have h2 : lam i0 * (1 - wz w (s i0)) ≤ ∑ j, lam j * (1 - wz w (s j)) :=
    Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ i0)
  have h3 : lam i0 ≤ lam i0 * (1 - wz w (s i0)) := by
    nlinarith [hlam i0]
  nlinarith

end ProperEqExtensive.Sec3

open ProperEqExtensive in
theorem solution {d : ℕ} {ι : Type} [Fintype ι] (w : Fin d → ℤ)
    (s : ι → Fin (d + 1) → ℝ) (hs : ∀ j, s j ∈ partX w) (lam : ι → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hsum : ∑ j, lam j = 1)
    (x : Fin (d + 1) → ℝ) (hx : x = ∑ j, lam j • s j) (i0 : ι) (hwz : wz w (s i0) ≤ 0)
    (ε : ℝ) (hε : ε < 1 / 2) (ht : x 0 ≤ ε * lam i0) :
    (1 - 2 * ε) * lam i0 ≤ 1 - wz w x - 2 * x 0 :=
  ProperEqExtensive.Sec3.lemma_3_5_core' w s hs lam hlam hsum x hx i0 hwz ε hε ht

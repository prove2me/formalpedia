-- Prove2me | solution 1 for FourierRankQLB.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:43:34.022292+00:00
-- url     : https://prove2.me/submissions/0fca354d-511c-4450-a675-028564b46564

import Mathlib
import Definitions.hex_78.hex_f5.Def_FourierRankQLB_signObj
import Definitions.hex_fb.hex_ce.Def_FourierRankQLB_signAvg

open Matrix FourierRankQLB

private noncomputable def sgnSum {d : ℕ} (u : Fin d → ℝ) (σ : SignVec d) : ℝ :=
  ∑ i, u i * boolSign (σ i)

private lemma sum_cons {d : ℕ} (f : SignVec (d + 1) → ℝ) :
    ∑ σ, f σ = ∑ τ : SignVec d, (f (Fin.cons true τ) + f (Fin.cons false τ)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, ← Finset.sum_add_distrib]
  rfl

private lemma sgnSum_cons {d : ℕ} (u : Fin (d + 1) → ℝ) (b : Bool) (τ : SignVec d) :
    sgnSum u (Fin.cons b τ) = u 0 * boolSign b + sgnSum (fun i => u i.succ) τ := by
  simp [sgnSum, Fin.sum_univ_succ]

private lemma moments {d : ℕ} (u : Fin d → ℝ) :
    ∑ σ, sgnSum u σ ^ 2 = 2 ^ d * ∑ i, u i ^ 2 ∧
      ∑ σ, sgnSum u σ ^ 4 = 2 ^ d * (3 * (∑ i, u i ^ 2) ^ 2 - 2 * ∑ i, u i ^ 4) := by
  induction d with
  | zero => simp [sgnSum]
  | succ d ih =>
    obtain ⟨h2, h4⟩ := ih (fun i => u i.succ)
    simp only [sum_cons, sgnSum_cons, boolSign, if_true, Bool.false_eq_true, if_false]
    constructor
    · have : ∀ τ : SignVec d, (u 0 * 1 + sgnSum (fun i => u i.succ) τ) ^ 2 +
          (u 0 * -1 + sgnSum (fun i => u i.succ) τ) ^ 2 =
          2 * u 0 ^ 2 + 2 * sgnSum (fun i => u i.succ) τ ^ 2 := fun τ => by ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, h2, Finset.sum_const,
        Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
        Fin.sum_univ_succ (f := fun i => u i ^ 2), nsmul_eq_mul]
      simp; ring
    · have : ∀ τ : SignVec d, (u 0 * 1 + sgnSum (fun i => u i.succ) τ) ^ 4 +
          (u 0 * -1 + sgnSum (fun i => u i.succ) τ) ^ 4 =
          2 * u 0 ^ 4 + 12 * u 0 ^ 2 * sgnSum (fun i => u i.succ) τ ^ 2 +
            2 * sgnSum (fun i => u i.succ) τ ^ 4 := fun τ => by ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, h2, h4, Finset.sum_const,
        Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
        Fin.sum_univ_succ (f := fun i => u i ^ 2), Fin.sum_univ_succ (f := fun i => u i ^ 4),
        nsmul_eq_mul]
      simp; ring

theorem solution {d : ℕ} (u : Fin d → ℝ) (hu : ∑ i, u i ^ 2 = 1) :
    signAvg (fun σ => (d : ℝ) * (u ⬝ᵥ signObj σ) ^ 2) = 1 ∧
      signAvg (fun σ => ((d : ℝ) * (u ⬝ᵥ signObj σ) ^ 2) ^ 2) = 3 - 2 * ∑ i, u i ^ 4 ∧
      3 - 2 * ∑ i, u i ^ 4 ≤ 3 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp at hu
  have key : ∀ σ : SignVec d, (d : ℝ) * (u ⬝ᵥ signObj σ) ^ 2 = sgnSum u σ ^ 2 := by
    intro σ
    have hpos : (0 : ℝ) < d := by exact_mod_cast hd
    have hs : √(d : ℝ) ^ 2 = d := Real.sq_sqrt hpos.le
    have hne : √(d : ℝ) ≠ 0 := by positivity
    simp only [dotProduct, signObj, sgnSum, mul_div_assoc', ← Finset.sum_div, div_pow, hs]
    field_simp
  obtain ⟨h2, h4⟩ := moments u
  have h2pos : (2 : ℝ) ^ d ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · simp only [signAvg, key, h2, hu]; field_simp
  · simp only [signAvg, key, ← pow_mul, h4, hu]; field_simp
  · have : 0 ≤ ∑ i, u i ^ 4 := Finset.sum_nonneg fun i _ => by positivity
    linarith

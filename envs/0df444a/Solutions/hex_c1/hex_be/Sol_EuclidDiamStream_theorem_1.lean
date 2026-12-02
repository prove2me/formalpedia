-- Prove2me | solution 1 for EuclidDiamStream.theorem_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:55:19.052001+00:00
-- url     : https://prove2.me/submissions/5687d209-f9b2-458f-a0f3-fc01e0d3c2c3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_a5.hex_25.Thm_EuclidDiamStream_lemma_3_9
import Theorems.hex_36.hex_97.Thm_EuclidDiamStream_theorem_2

section
namespace EuclidDiamStream.Dev.Thm1
open EuclidDiamStream

lemma outer_add_compl' {α : Type*} (p : PMF α) (E : Set α) :
    p.toOuterMeasure E + p.toOuterMeasure Eᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
  have : ∀ x, E.indicator p x + Eᶜ.indicator p x = p x := fun x => by
    have := Set.indicator_self_add_compl E p
    exact congrFun this x
  simp only [this]
  exact p.tsum_coe

lemma success_of_error {s : ℕ} {n : ℕ} {c : ℝ} {Δ : ℕ} {P U : ℕ+}
    {T : Matrix (Fin s) (Point (hardDim n c) Δ) ℤ} {Dec : (Fin s → ℤ) → Bool} {δ : ℝ}
    (hδ : δ ≤ 1) (hδn : 0 ≤ δ) (h : hardError n c Δ P U T Dec ≤ ENNReal.ofReal δ) :
    ENNReal.ofReal (1 - δ) ≤ hardSuccess n c Δ P U T Dec := by
  have hsum := outer_add_compl' (hardDist n c Δ P U)
    {v | some (Dec (T.mulVec v)) = diamGap (hardScale n c) c n v}
  have hcompl : ({v | some (Dec (T.mulVec v)) = diamGap (hardScale n c) c n v}ᶜ :
      Set (Point (hardDim n c) Δ → ℤ)) =
      {v | some (Dec (T.mulVec v)) ≠ diamGap (hardScale n c) c n v} := by
    ext v; simp
  rw [hcompl] at hsum
  unfold hardError at h
  unfold hardSuccess
  have h1 : ENNReal.ofReal δ + ENNReal.ofReal (1 - δ) = 1 := by
    rw [← ENNReal.ofReal_add hδn (by linarith)]; simp
  refine (ENNReal.add_le_add_iff_left (ENNReal.ofReal_ne_top (r := δ))).mp ?_
  rw [h1, ← hsum]
  rw [add_comm]; gcongr

end EuclidDiamStream.Dev.Thm1

namespace EuclidDiamStream
open Dev.Thm1

theorem chk_theorem_1 :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ,
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ c : ℝ, 1 < c → ∀ n : ℕ, n₀ ≤ n → ∀ Δ : ℕ, 1 ≤ Δ →
      ∀ (R W : Type) [Fintype R] (A : StreamAlg (Point (hardDim n c) Δ) R W),
        A.Solves (hardScale n c) c n δ →
        ∀ m : ℕ,
          ENNReal.ofReal ((n : ℝ) ^ (C / (c ^ 2 * Real.logb 2 (2 * c))) * Real.logb 2 ((m : ℝ) + 1)) ≤
            ((A.spaceComplexity m : ℕ∞) : ENNReal) := by
  obtain ⟨_, h2, h3⟩ := EuclidDiamStream.theorem_2
  obtain ⟨δ₂, hδ₂, C₂, hC₂, n₂, H3⟩ := h3
  obtain ⟨K₁, K₂, hK₁, hK₂, L⟩ := EuclidDiamStream.lemma_3_9
  set δ' : ℝ := min δ₂ 1 with hδ'
  have hδ'pos : 0 < δ' := lt_min hδ₂ one_pos
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  have hδ'2 : δ' ≤ δ₂ := min_le_left _ _
  obtain ⟨n₁, H2⟩ := h2 (δ' / 2) (by positivity)
  refine ⟨δ' / (2 * K₂), by positivity, C₂, hC₂, max (max n₂ n₁) 2, ?_⟩
  intro δ hδ hδle c hc n hn Δ hΔ R W _ A hA m
  have hn₂ : n₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn₁ : n₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  set N : ℝ := (Fintype.card (Point (hardDim n c) Δ) : ℝ)
  set Λ : ℕ := ⌈K₁ * (((m : ℝ) ^ 2 * N) ^ (N / 2))⌉₊ with hΛ
  obtain ⟨P, U, HP⟩ := H3 δ' hδ'pos hδ'2 c hc n hn₂ Δ hΔ Λ
  obtain ⟨s, lam, T, Dec, hT, hlam, hs, herr⟩ := L δ hδ c hc n hn2 Δ hΔ P U R W A hA m hm
  have hTΛ : IsLinearSketch T Λ := by
    intro i x
    have h1 := hT i x
    have h2 : (lam : ℝ) ≤ Λ := hlam.trans (Nat.le_ceil _)
    have h3 : lam ≤ Λ := by exact_mod_cast h2
    exact h1.trans (by exact_mod_cast h3)
  have hnone := H2 n c Δ P U hn₁ hc hΔ
  have hKδ : K₂ * δ ≤ δ' / 2 := by
    have := mul_le_mul_of_nonneg_left hδle hK₂.le
    calc K₂ * δ ≤ K₂ * (δ' / (2 * K₂)) := this
      _ = δ' / 2 := by field_simp
  have herr2 : hardError n c Δ P U T Dec ≤ ENNReal.ofReal δ' := by
    refine herr.trans ((add_le_add (ENNReal.ofReal_le_ofReal hKδ) hnone).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal; linarith
  have hsucc := success_of_error hδ'1 hδ'pos.le herr2
  have hsn := HP s T Dec hTΛ hsucc
  refine le_trans ?_ hs
  rw [ENNReal.ofReal_mul (by positivity)]
  have : ENNReal.ofReal ((n : ℝ) ^ (C₂ / (c ^ 2 * Real.logb 2 (2 * c)))) ≤ (s : ENNReal) := by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hsn
  gcongr

end EuclidDiamStream
end
theorem solution : type_of% @EuclidDiamStream.chk_theorem_1 := @EuclidDiamStream.chk_theorem_1

-- Prove2me | solution 1 for EuclidDiamStream.lemma_3_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:52:39.227233+00:00
-- url     : https://prove2.me/submissions/db058af8-2b6c-410a-a1b4-3197eae1a25f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_7c.hex_3b.Thm_EuclidDiamStream_claim_A_2
import Definitions.hex_61.hex_2e.Def_EuclidDiamStream_IsBallSubspaceEvading

section
namespace EuclidDiamStream.Dev.Lemma33

open EuclidDiamStream

theorem bound (n Q : ℕ) (hn : 2 ≤ n) (hQ : 1 ≤ Q) (P U : ℕ+) (hU : (U : ℕ) = 200 * n * Q) :
    2 * Q < (P : ℕ) * (U : ℕ) ∧
    (99 / 100 : ℝ) ≤ (1 - 2 * (Q : ℝ) / ((P : ℕ) * (U : ℕ) : ℝ)) ^ (n - 1) := by
  have hP : (1 : ℕ) ≤ (P : ℕ) := P.pos
  rw [hU]
  have hnQ : 1 ≤ n * Q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  constructor
  · calc 2 * Q < 200 * n * Q := by nlinarith
      _ = 1 * (200 * n * Q) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hP
  · have hn' : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hPr : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast hP
    have hpos : (0 : ℝ) < 200 * n * Q := by positivity
    set x : ℝ := 2 * (Q : ℝ) / (((P : ℕ) : ℝ) * ((200 * n * Q : ℕ) : ℝ)) with hx
    have hx0 : 0 ≤ x := by positivity
    have hxle : x ≤ 1 / (100 * n) := by
      rw [hx, div_le_div_iff₀ (by push_cast; positivity) (by positivity)]
      push_cast
      have : (0:ℝ) ≤ n * Q * (((P:ℕ):ℝ) - 1) := by
        apply mul_nonneg (by positivity) (by linarith)
      nlinarith
    have hx1 : x * ((n - 1 : ℕ) : ℝ) ≤ 1 / 100 := by
      calc x * ((n - 1 : ℕ) : ℝ) ≤ 1 / (100 * n) * n := by
            apply mul_le_mul hxle hn' (by positivity) (by positivity)
        _ = 1 / 100 := by field_simp
    have hx2 : x ≤ 1 := by
      have : 1 / (100 * (n:ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    have hb := one_add_mul_le_pow (a := -x) (by linarith) (n - 1)
    have : (1 - x) ^ (n - 1) = (1 + -x) ^ (n - 1) := by ring_nf
    rw [this]
    nlinarith

end EuclidDiamStream.Dev.Lemma33

open EuclidDiamStream in
open Classical in
theorem EuclidDiamStream.chk_lemma_3_3 (δ : ℝ) (hδ : 0 < δ) :
    ∃ d₀ : ℕ, ∀ (n : ℕ) (c : ℝ) (Δ : ℕ), 2 ≤ n → 1 < c → 1 ≤ Δ → d₀ ≤ EuclidDiamStream.hardDim n c →
      ∀ lam : ℕ, ∃ P U : ℕ+,
        ∀ (s : ℕ) (T : Matrix (Fin s) (Point (EuclidDiamStream.hardDim n c) Δ) ℤ) (Dec : (Fin s → ℤ) → Bool),
          IsLinearSketch T lam → hardError n c Δ P U T Dec ≤ ENNReal.ofReal δ →
          IsBallSubspaceEvading (4 * δ) (hardTau n c)
            (fun (u : Cube (hardDim n c)) (i : Fin s) => (T i (embed Δ u) : ℝ)) := by
  obtain ⟨d₀, hd⟩ := EuclidDiamStream.claim_A_2 δ hδ
  refine ⟨d₀, fun n c Δ hn hc hΔ hd0 lam => ?_⟩
  obtain ⟨P, Q, hQ, h⟩ := hd n c Δ hn hc hΔ hd0 lam
  have hpos : 0 < 200 * n * Q := by
    have : 1 ≤ n := by omega
    positivity
  refine ⟨P, ⟨200 * n * Q, hpos⟩, fun s T Dec hT he => ?_⟩
  obtain ⟨h1, h2⟩ := EuclidDiamStream.Dev.Lemma33.bound n Q hn hQ P ⟨200 * n * Q, hpos⟩ rfl
  have := h _ h1 h2 s T Dec hT he
  unfold IsBallSubspaceEvading
  convert this
end
theorem solution : type_of% @EuclidDiamStream.chk_lemma_3_3 := @EuclidDiamStream.chk_lemma_3_3

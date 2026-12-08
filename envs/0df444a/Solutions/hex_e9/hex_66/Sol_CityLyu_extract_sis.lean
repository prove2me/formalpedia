-- Prove2me | solution 1 for CityLyu.extract_sis
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:22.250405+00:00
-- url     : https://prove2.me/submissions/bfdd01e0-86c6-41cf-8a88-f0d59a89c0e6

import Mathlib
import Definitions.hex_89.hex_c4.Def_CityLyu

namespace CityLyuSol
open Finset CityLyu

theorem red_add (q : ℕ) {ι : Type*} (a b : ι → ℤ) : red q (a + b) = red q a + red q b := by
  funext i; simp [red]

theorem red_sub (q : ℕ) {ι : Type*} (a b : ι → ℤ) : red q (a - b) = red q a - red q b := by
  funext i; simp [red]

theorem red_mulVec {m k : ℕ} (q : ℕ) (S : Matrix (Fin m) (Fin k) ℤ) (c : Fin k → ℤ) :
    red q (S.mulVec c) = (S.map (Int.cast : ℤ → ZMod q)).mulVec (red q c) := by
  funext i
  simp [red, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]

theorem A_resp {n m k q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q)) (S : Matrix (Fin m) (Fin k) ℤ)
    (y : Fin m → ℤ) (c : Fin k → ℤ) :
    A.mulVec (red q (y + S.mulVec c)) = A.mulVec (red q y) + (pk A S).mulVec (red q c) := by
  rw [red_add, Matrix.mulVec_add, red_mulVec, Matrix.mulVec_mulVec, pk]

end CityLyuSol

open Finset

theorem solution {n m k q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q))
    (S : Matrix (Fin m) (Fin k) ℤ) (κ B β : ℕ) (hS : CityLyu.Masks S κ (β : ℤ))
    (w : Fin n → ZMod q) (c c' : Fin k → ℤ) (z z' : Fin m → ℤ)
    (hc : c ∈ CityLyu.chal k κ) (hc' : c' ∈ CityLyu.chal k κ)
    (h : CityLyu.Verify A (CityLyu.pk A S) ((B : ℤ) - β) w c z)
    (h' : CityLyu.Verify A (CityLyu.pk A S) ((B : ℤ) - β) w c' z') :
    A.mulVec (CityLyu.red q (CityLyu.extract S c c' z z')) = 0 ∧
      CityLyu.InBox (2 * (B : ℤ)) (CityLyu.extract S c c' z z') ∧
      (CityLyu.IsSIS A (2 * (B : ℤ)) (CityLyu.extract S c c' z z') ↔
        z - z' ≠ S.mulVec (c - c')) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  have hA : A.mulVec (CityLyu.red q (CityLyu.extract S c c' z z')) = 0 := by
    unfold CityLyu.extract
    rw [CityLyuSol.red_sub, CityLyuSol.red_sub, CityLyuSol.red_mulVec, CityLyuSol.red_sub,
      Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_sub, h1, h1']
    simp only [CityLyu.pk]
    abel
  have hB : CityLyu.InBox (2 * (B : ℤ)) (CityLyu.extract S c c' z z') := by
    intro i
    have a1 := abs_le.mp (h2 i)
    have a2 := abs_le.mp (h2' i)
    have a3 := abs_le.mp (hS c hc i)
    have a4 := abs_le.mp (hS c' hc' i)
    have e : CityLyu.extract S c c' z z' i = z i - z' i - (S.mulVec c i - S.mulVec c' i) := by
      simp [CityLyu.extract, Matrix.mulVec_sub]
    rw [e, abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
  refine ⟨hA, hB, ?_⟩
  unfold CityLyu.IsSIS
  constructor
  · rintro ⟨hne, -, -⟩ heq
    exact hne (by unfold CityLyu.extract; rw [heq, sub_self])
  · intro hne
    refine ⟨?_, hB, hA⟩
    intro h0
    exact hne (sub_eq_zero.mp h0)

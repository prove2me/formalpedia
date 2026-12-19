-- Prove2me | solution 1 for ProperEqExtensive.Sec3.partX_vertex_t
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:12:52.972246+00:00
-- url     : https://prove2.me/submissions/3702e3ae-1ee7-4570-ad7c-39a6fd4c616b

import Mathlib
import Definitions.hex_c3.hex_60.Def_ProperEqExtensive_Poly
import Theorems.hex_08.hex_9f.Thm_ProperEqExtensive_Sec3_partX_conv_repr

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

theorem partX_vertex_t' {d : ℕ} (w : Fin d → ℤ) (s : Fin (d + 1) → ℝ)
    (hs : s ∈ Set.extremePoints ℝ (partX w)) : s = Pi.single 0 1 ∨ s 0 = 0 := by
  have hmem := hs.1
  obtain ⟨t, ht0, ht1, z, hz, hw, hrepr⟩ := (partX_conv_repr w s).1 hmem
  have hs0 : s 0 = t := by rw [hrepr]; simp
  rcases eq_or_lt_of_le ht0 with h0 | h0
  · right; rw [hs0, ← h0]
  rcases eq_or_lt_of_le ht1 with h1 | h1
  · left; rw [hrepr, h1]; simp
  · left
    have hbot : (Pi.single 0 1 : Fin (d + 1) → ℝ) ∈ partX w := by
      refine (partX_conv_repr w _).2 ⟨1, by norm_num, le_rfl, fun _ => 0, fun i => by simp,
        by simp, by simp⟩
    have hp : (Fin.cons 0 z : Fin (d + 1) → ℝ) ∈ partX w := by
      refine (partX_conv_repr w _).2 ⟨0, le_rfl, by norm_num, z, hz, hw, by simp⟩
    have hseg : s ∈ openSegment ℝ (Pi.single 0 1 : Fin (d + 1) → ℝ) (Fin.cons 0 z) :=
      ⟨t, 1 - t, h0, by linarith, by ring, hrepr.symm⟩
    have := (mem_extremePoints.1 hs).2 _ hbot _ hp hseg
    exact this.1.symm

end ProperEqExtensive.Sec3

open ProperEqExtensive in
theorem solution {d : ℕ} (w : Fin d → ℤ) (s : Fin (d + 1) → ℝ)
    (hs : s ∈ Set.extremePoints ℝ (partX w)) : s = Pi.single 0 1 ∨ s 0 = 0 :=
  ProperEqExtensive.Sec3.partX_vertex_t' w s hs

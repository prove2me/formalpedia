-- Prove2me | solution 1 for Sublemma.MO.mo_223156
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:41:27.245248+00:00
-- url     : https://prove2.me/submissions/1c8c8c4e-dff0-4762-97c2-4a819551ee71

import Mathlib
import Definitions.hex_1e.hex_95.Def_Sublemma_Rem_mo_223156

set_option autoImplicit false

open Problem

namespace OMA.P223156

open Problem

lemma gen (k M : ℕ) (hM : 0 < M) (bad : List ℤ)
    (h : ∀ p ∈ ((List.range M).map (fun x : ℕ => ((x : ℤ) ^ k) % (M : ℤ))).dedup,
      ∀ q ∈ ((List.range M).map (fun x : ℕ => ((x : ℤ) ^ k) % (M : ℤ))).dedup,
      ∀ r ∈ ((List.range M).map (fun x : ℕ => ((x : ℤ) ^ k) % (M : ℤ))).dedup,
      ∀ a ∈ [(1 : ℤ), -1], ∀ b ∈ [(1 : ℤ), -1], ∀ c ∈ [(1 : ℤ), -1],
      (a * p + b * q + c * r) % (M : ℤ) ∉ bad) :
    Avoids k M bad := by
  rintro n ⟨x, y, z, a, b, c, ha, hb, hc, rfl⟩
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have key : ∀ t : ℤ, (t ^ k) % (M : ℤ) ∈
      ((List.range M).map (fun x : ℕ => ((x : ℤ) ^ k) % (M : ℤ))).dedup := by
    intro t
    have h0 := Int.emod_nonneg t hM'.ne'
    have h1 := Int.emod_lt_of_pos t hM'
    rw [List.mem_dedup, List.mem_map]
    refine ⟨(t % (M : ℤ)).toNat, List.mem_range.mpr (by omega), ?_⟩
    have e : ((t % (M : ℤ)).toNat : ℤ) = t % (M : ℤ) := by omega
    rw [e]
    exact (((Int.mod_modEq t M).pow k)).eq
  have hmod : (a * x ^ k + b * y ^ k + c * z ^ k) % (M : ℤ) =
      (a * (x ^ k % (M : ℤ)) + b * (y ^ k % (M : ℤ)) + c * (z ^ k % (M : ℤ))) % (M : ℤ) := by
    have h1 := Int.ModEq.mul_left a (Int.mod_modEq (x ^ k) M).symm
    have h2 := Int.ModEq.mul_left b (Int.mod_modEq (y ^ k) M).symm
    have h3 := Int.ModEq.mul_left c (Int.mod_modEq (z ^ k) M).symm
    exact (h1.add h2).add h3
  rw [hmod]
  exact h _ (key x) _ (key y) _ (key z) a (by rcases ha with rfl | rfl <;> simp) b
    (by rcases hb with rfl | rfl <;> simp) c (by rcases hc with rfl | rfl <;> simp)

lemma s2 : S 2 = Set.univ := by
  ext n
  simp only [Set.mem_univ, iff_true]
  rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact ⟨m + 1, m, 1, 1, -1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl, by ring⟩
  · exact ⟨m + 3, m + 2, 2, 1, -1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl, by ring⟩

end OMA.P223156

set_option maxHeartbeats 4000000 in
open OMA.P223156 in
theorem solution : S 2 = Set.univ ∧ Avoids 3 9 [4, 5] ∧ Avoids 4 8 [4] ∧ Avoids 5 11 [4, 5, 6, 7] ∧
    Avoids 6 9 [4, 5] ∧ Avoids 6 13 [4, 5, 6, 7, 8, 9] ∧ Avoids 7 29 [8, 9, 20, 21] ∧
    Avoids 7 43 [10, 16, 17, 26, 27, 33] ∧
    Avoids 7 49 [4, 9, 15, 22, 23, 24, 25, 26, 27, 34, 40, 45] :=
  ⟨s2, gen 3 9 (by norm_num) [4, 5] (by decide +kernel),
    gen 4 8 (by norm_num) [4] (by decide +kernel),
    gen 5 11 (by norm_num) [4, 5, 6, 7] (by decide +kernel),
    gen 6 9 (by norm_num) [4, 5] (by decide +kernel),
    gen 6 13 (by norm_num) [4, 5, 6, 7, 8, 9] (by decide +kernel),
    gen 7 29 (by norm_num) [8, 9, 20, 21] (by decide +kernel),
    gen 7 43 (by norm_num) [10, 16, 17, 26, 27, 33] (by decide +kernel),
    gen 7 49 (by norm_num) [4, 9, 15, 22, 23, 24, 25, 26, 27, 34, 40, 45] (by decide +kernel)⟩

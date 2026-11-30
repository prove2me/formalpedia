-- Prove2me | solution 2 for CircuitLowerBound.stCode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T08:18:49.192752+00:00
-- url     : https://prove2.me/submissions/60e0cf84-a7ec-4760-88f7-1bbb74224268

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_96.hex_55.Def_CircuitLowerBound_Interfaces
import Mathlib.Tactic
import Definitions.hex_8e.hex_21.Def_CircuitLowerBound_Small
import Theorems.hex_e2.hex_e0.Thm_CircuitLowerBound_SmallFacts_ones_append
import Theorems.hex_f6.hex_37.Thm_CircuitLowerBound_SmallFacts_rest_append
import Theorems.hex_50.hex_15.Thm_CircuitLowerBound_SmallFacts_bits_foldr
import Theorems.hex_9d.hex_05.Thm_CircuitLowerBound_SmallFacts_le_foldr
import Theorems.hex_a9.hex_6f.Thm_CircuitLowerBound_SmallFacts_fld_flatten
import Theorems.hex_47.hex_12.Thm_CircuitLowerBound_SmallFacts_getD_flat15
import Theorems.hex_f3.hex_80.Thm_CircuitLowerBound_SmallFacts_length_flat15
import Theorems.hex_cf.hex_4e.Thm_Groundwork_length_toWord
import Theorems.hex_37.hex_fd.Thm_Groundwork_mem_words
attribute [local simp] Groundwork.length_toWord
attribute [local simp] Groundwork.mem_words



set_option autoImplicit false
section
section
open CircuitLowerBound
open ENP Groundwork
open SmallFacts
namespace CircuitLowerBound
theorem _root_.solution : StCode := by
  intro e a₀
  obtain ⟨k₀, l₀, X⟩ := e
  obtain ⟨nums, hnums⟩ : ∃ nums, nums = k₀ :: l₀ :: (X.map n15).flatten := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = nums.sum + 1 := ⟨_, rfl⟩
  have hlt : ∀ x ∈ nums, x < 2 ^ W := fun x hx =>
    lt_of_le_of_lt (List.single_le_sum (by simp) x hx) (lt_trans (Nat.lt_succ_self _) (hW ▸ Nat.lt_two_pow_self))
  obtain ⟨v, hv⟩ : ∃ v, v = (nums.map (toWord W)).flatten ++ [true] := ⟨_, rfl⟩
  have hlen : nums.length = 2 + 15 * X.length := by rw [hnums, List.length_cons, List.length_cons, length_flat15]; omega
  have hvlen : v.length = nums.length * W + 1 := by
    rw [hv, List.length_append, List.length_flatten, List.map_map]
    have : (nums.map (List.length ∘ toWord W)) = List.replicate nums.length W := by
      rw [List.eq_replicate_iff]; simp
    rw [this]; simp
  have hf : ∀ i, i < nums.length → fld W v i = nums.getD i 0 := fun i hi => by rw [hv]; exact fld_flatten W _ nums hlt i hi
  refine ⟨((List.replicate a₀ true ++ false :: (List.replicate W true ++ false :: (nums.map (toWord W)).flatten)) ++ [true]).foldr Nat.bit 0, ?_, ?_⟩
  · rw [List.append_assoc]; exact le_foldr _ _
  · rw [codeOf, bits_foldr, List.append_assoc, List.cons_append, rest_append, List.append_assoc, List.cons_append, ← hv, codeOfWord, ones_append, rest_append]
    have hR : (v.length - 2 * W) / (15 * W) = X.length := by
      rw [hvlen, hlen]
      have : (2 + 15 * X.length) * W + 1 - 2 * W = 15 * W * X.length + 1 := by
        have : (2 + 15 * X.length) * W = 2 * W + 15 * W * X.length := by ring
        omega
      rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have e0 : nums.getD 0 0 = k₀ := by rw [hnums]; rfl
    have e1 : nums.getD 1 0 = l₀ := by rw [hnums]; rfl
    rw [hR, hf 0 (by omega), hf 1 (by omega), e0, e1]
    have hlit : ∀ r < X.length, ∀ i, i + 5 ≤ 15 → ∀ l : TLit, (∀ f < 5, (n15 (X.getD r zeroCl)).getD (i + f) 0 = (n5 l).getD f 0) → litOf W v (2 + 15 * r + i) = l := by
      intro r hr i hi l hl
      have hg : ∀ f < 5, fld W v (2 + 15 * r + i + f) = (n5 l).getD f 0 := by
        intro f hf5
        rw [hf _ (by omega), hnums, show 2 + 15 * r + i + f = (15 * r + (i + f)) + 1 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ,
          getD_flat15 X r (i + f) hr (by omega), hl f hf5]
      have g0 := hg 0 (by omega)
      have g1 := hg 1 (by omega)
      have g2 := hg 2 (by omega)
      have g3 := hg 3 (by omega)
      have g4 := hg 4 (by omega)
      simp only [Nat.add_zero] at g0
      rw [litOf, g0, g1, g2, g3, g4]
      obtain ⟨x1, x2, x3, x4, x5⟩ := l
      cases x5 <;> simp [n5]
    refine congrArg (fun z => (k₀, l₀, z)) ?_
    apply List.ext_getElem
    · simp
    · intro r h1 h2
      have hr : r < X.length := h2
      simp only [List.getElem_map, List.getElem_range]
      have hc : X.getD r zeroCl = X[r] := List.getD_eq_getElem _ _ hr
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · exact hlit r hr 0 (by omega) _ fun f hf5 => by rw [hc]; interval_cases f <;> rfl
      · exact hlit r hr 5 (by omega) _ fun f hf5 => by rw [hc]; interval_cases f <;> rfl
      · exact hlit r hr 10 (by omega) _ fun f hf5 => by rw [hc]; interval_cases f <;> rfl
end CircuitLowerBound

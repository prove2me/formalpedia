-- Prove2me | solution 1 for N4Code.W3primeSumWide_strict
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:32:49.282593+00:00
-- url     : https://prove2.me/submissions/320caa04-bc5c-4f03-bae2-89492735e26b

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_9b.hex_f7.Thm_N4Code_Even_add_of_iff
import Theorems.hex_f5.hex_18.Thm_N4Code_W3primeMem_witness
import Theorems.hex_b2.hex_88.Thm_N4Code_witness_binomial_pos

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (d : ℕ)
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (h36 : count C 3 ≤ count C 6) (h35 : count C 3 ≤ count C 5)
    (hlt : count C 3 < count C 6) (h6 : 2 ≤ count C 6)
    (hd : n + 1 ≤ count C 6 + 2 * d) :
    W3primeSum C d < W3primeSumWide C d := by
  have hsub_even : Even (count C 6 - count C 3) := (Nat.even_sub h36).2 hpar36.symm
  rcases hsub_even with ⟨rr, hrr⟩
  have hrr2 : count C 6 - count C 3 = 2 * rr := by omega
  have hdiv : (count C 6 - count C 3) / 2 = rr := by
    rw [hrr2, Nat.mul_div_right rr (by decide : 0 < 2)]
  have havg : (count C 3 + count C 6) / 2 = count C 3 + rr := by
    have hpar_sum : Even (count C 3 + count C 6) := Even_add_of_iff hpar36
    rcases hpar_sum with ⟨kk, hkk⟩
    have hkk2 : count C 3 + count C 6 = 2 * kk := by omega
    have hrel : kk = count C 3 + rr := by omega
    rw [hkk2, Nat.mul_div_right kk (by decide : 0 < 2), hrel]
  let S := Finset.Icc 0 ((count C 3 + count C 6) / 2)
  let B' : ℕ → ℕ → ℕ := fun w3 w6 =>
    if W3primeMem C d w3 w6 then
      Nat.choose (count C 3) (w6 - rr) * Nat.choose (count C 5) (w5Arg C w6) *
        Nat.choose (count C 6) (rr + w3)
    else 0
  let G : ℕ → ℕ := fun w3 => ∑ w6 ∈ S, B' w3 w6
  have h6sub : S ⊆ Finset.Icc 0 (count C 6) := by
    intro x hx
    have hxle : x ≤ (count C 3 + count C 6) / 2 := (Finset.mem_Icc.mp hx).2
    have hxle' : x ≤ count C 3 + rr := by
      rw [havg] at hxle
      exact hxle
    have h6eq : count C 6 = count C 3 + 2 * rr := by omega
    simpa [Finset.mem_Icc] using le_trans hxle' (by omega)
  have h3sub : Finset.Icc 0 (count C 3) ⊆ S := by
    intro x hx
    have hxle : x ≤ count C 3 := (Finset.mem_Icc.mp hx).2
    have h : x ≤ count C 3 + rr := by omega
    simpa [S, Finset.mem_Icc, havg] using h
  have hshrink : W3primeSum C d = ∑ w3 ∈ Finset.Icc 0 (count C 3), G w3 := by
    unfold W3primeSum G
    apply Finset.sum_congr rfl; intro w3 hw3
    rw [hdiv]
    exact (Finset.sum_subset h6sub (by
      intro w6 hw6Icc hw6not
      have hw6gt : (count C 3 + count C 6) / 2 < w6 := by
        have hle : w6 ≤ count C 6 := (Finset.mem_Icc.mp hw6Icc).2
        have hnot : w6 ∉ S := hw6not
        have hnotle : ¬ w6 ≤ (count C 3 + count C 6) / 2 := by
          intro h
          exact hnot (by dsimp [S]; simp [Finset.mem_Icc, h])
        omega
      have hlt : count C 3 < w6 - rr := by
        rw [havg] at hw6gt
        omega
      have hchoose : Nat.choose (count C 3) (w6 - rr) = 0 := Nat.choose_eq_zero_of_lt hlt
      by_cases hW : W3primeMem C d w3 w6
      · rw [if_pos hW, hchoose]; simp
      · rw [if_neg hW])).symm
  have hwide : W3primeSumWide C d = ∑ w3 ∈ S, G w3 := by
    unfold W3primeSumWide G
    dsimp [S, B']
    rw [hdiv]
  let avg := (count C 3 + count C 6) / 2
  have hwmem : W3primeMem C d avg (count C 6 / 2) := W3primeMem_witness C d hpar36 h6 hd
  have hbpos : 0 < Nat.choose (count C 3) ((count C 6) / 2 - (count C 6 - count C 3) / 2) *
      Nat.choose (count C 5) (w5Arg C ((count C 6) / 2)) *
      Nat.choose (count C 6) ((count C 6 - count C 3) / 2 + (count C 3 + count C 6) / 2) := by
    exact witness_binomial_pos C hpar36 hpar35 hpar53 h36 h35 h6
  have hBpos : 0 < B' avg (count C 6 / 2) := by
    change 0 < (if W3primeMem C d avg (count C 6 / 2) then
      Nat.choose (count C 3) ((count C 6) / 2 - rr) * Nat.choose (count C 5) (w5Arg C ((count C 6) / 2)) *
        Nat.choose (count C 6) (rr + avg) else 0)
    rw [if_pos hwmem]
    dsimp [avg]
    simpa [hdiv, havg] using hbpos
  have hGpos : 0 < G avg := by
    dsimp [G]
    have hmem6 : count C 6 / 2 ∈ S := by
      dsimp [S]
      simp [Finset.mem_Icc]
      exact Nat.div_le_div_right (by omega : count C 6 ≤ count C 3 + count C 6)
    exact lt_of_lt_of_le hBpos (Finset.single_le_sum (by intro w6 hw6; dsimp [B']; exact Nat.zero_le _) hmem6)
  have havg_not : avg ∉ Finset.Icc 0 (count C 3) := by
    dsimp [avg]
    rw [havg]
    simp [Finset.mem_Icc]
    omega
  have havgS : avg ∈ S := by
    dsimp [S, avg]
    simp [Finset.mem_Icc]
  have h3sub_erase : Finset.Icc 0 (count C 3) ⊆ S.erase avg := by
    intro x hx
    refine Finset.mem_erase.mpr ⟨?_, h3sub hx⟩
    intro hxeq
    have h : avg ∈ Finset.Icc 0 (count C 3) := by
      rw [← hxeq]
      exact hx
    exact havg_not h
  have hle : (∑ w3 ∈ Finset.Icc 0 (count C 3), G w3) ≤ ∑ w3 ∈ S.erase avg, G w3 := by
    exact Finset.sum_le_sum_of_subset_of_nonneg h3sub_erase (by intro w3 hw3 hnot; exact Nat.zero_le _)
  have hS : (∑ w3 ∈ S, G w3) = G avg + ∑ w3 ∈ S.erase avg, G w3 := by
    exact (Finset.add_sum_erase S G havgS).symm
  have hstrict : (∑ w3 ∈ Finset.Icc 0 (count C 3), G w3) < ∑ w3 ∈ S, G w3 := by
    rw [hS]
    omega
  rw [hshrink, hwide]
  exact hstrict
end N4Code

-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.exists_break
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:06:36.028435+00:00
-- url     : https://prove2.me/submissions/de3ba53e-3a39-460d-b38a-1764c2278207

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_a3.hex_ce.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_of_le_of_le
import Theorems.hex_fd.hex_2b.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_sub
import Theorems.hex_a8.hex_45.Thm_GroundTheory_PAdicHodge_Laurent_highIndex_le_lowIndex
import Theorems.hex_85.hex_68.Thm_GroundTheory_PAdicHodge_Laurent_highIndex_mem
import Theorems.hex_36.hex_32.Thm_GroundTheory_PAdicHodge_Laurent_le_highIndex
import Theorems.hex_28.hex_32.Thm_GroundTheory_PAdicHodge_Laurent_lowIndex_le
import Theorems.hex_e4.hex_2e.Thm_GroundTheory_PAdicHodge_Laurent_lowIndex_le_highIndex
import Theorems.hex_a9.hex_3a.Thm_GroundTheory_PAdicHodge_Laurent_lowIndex_mem
import Theorems.hex_7b.hex_3b.Thm_GroundTheory_PAdicHodge_Laurent_weight_lt_of_highIndex_lt
import Theorems.hex_ab.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_weight_lt_of_lt_lowIndex
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
open GroundTheory.PAdicHodge.Laurent
variable {a : ℤ → K} {α β : ℝ}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (hα : 0 < α) (hαβ : α ≤ β) (hA : ConvergesAt a α) (hB : ConvergesAt a β)
    (ha : a ≠ 0) {n : ℤ} (hn1 : lowIndex a α ≤ n) (hn2 : n < highIndex a β) :
    ∃ σ ∈ Set.Icc α β, lowIndex a σ ≤ n ∧ n < highIndex a σ := by
  have hconv : ∀ σ ∈ Set.Icc α β, ConvergesAt a σ := fun σ hσ =>
    hA.of_le_of_le hB hα hσ.1 hσ.2
  have hpos : ∀ σ ∈ Set.Icc α β, 0 < σ := fun σ hσ => hα.trans_le hσ.1
  have hβ : 0 < β := hα.trans_le hαβ
  by_cases h1 : n < highIndex a α
  · exact ⟨α, ⟨le_rfl, hαβ⟩, hn1, h1⟩
  by_cases h2 : lowIndex a β ≤ n
  · exact ⟨β, ⟨hαβ, le_rfl⟩, h2, hn2⟩
  push_neg at h1 h2
  have hLα := lowIndex_le_highIndex hα hA ha
  have hLβ := lowIndex_le_highIndex hβ hB ha
  have hαβ' : α < β := by
    rcases hαβ.lt_or_eq with h | h
    · exact h
    · subst h; omega
  set C := Finset.Icc (lowIndex a α) (highIndex a β)
  set C1 := C.filter (· ≤ n)
  set C2 := C.filter (n < ·)
  have hC1 : highIndex a α ∈ C1 := by simp only [C1, C, Finset.mem_filter, Finset.mem_Icc]; omega
  have hC2 : lowIndex a β ∈ C2 := by simp only [C2, C, Finset.mem_filter, Finset.mem_Icc]; omega
  have ne1 : C1.Nonempty := ⟨_, hC1⟩
  have ne2 : C2.Nonempty := ⟨_, hC2⟩
  set A : ℝ → ℝ := fun σ => C1.sup' ne1 fun k => ‖a k‖ * σ ^ k
  set B : ℝ → ℝ := fun σ => C2.sup' ne2 fun k => ‖a k‖ * σ ^ k
  have hw : ∀ k : ℤ, ContinuousOn (fun σ : ℝ => ‖a k‖ * σ ^ k) (Set.Icc α β) := fun k =>
    continuousOn_const.mul ((continuousOn_zpow₀ k).mono fun σ hσ =>
      Set.mem_compl_singleton_iff.2 (hpos σ hσ).ne')
  have hcont : ContinuousOn (fun σ => A σ - B σ) (Set.Icc α β) :=
    (ContinuousOn.finset_sup'_apply ne1 fun k _ => hw k).sub
      (ContinuousOn.finset_sup'_apply ne2 fun k _ => hw k)
  have hAle : ∀ σ ∈ Set.Icc α β, A σ ≤ gaussNorm a σ := fun σ hσ =>
    Finset.sup'_le _ _ fun k _ => (hconv σ hσ).le_gaussNorm k
  have hBle : ∀ σ ∈ Set.Icc α β, B σ ≤ gaussNorm a σ := fun σ hσ =>
    Finset.sup'_le _ _ fun k _ => (hconv σ hσ).le_gaussNorm k
  have hgα : 0 < A α - B α := by
    have e1 : gaussNorm a α ≤ A α := by
      rw [← show ‖a (highIndex a α)‖ * α ^ highIndex a α = gaussNorm a α from
        highIndex_mem hα hA ha]
      exact Finset.le_sup' (fun k => ‖a k‖ * α ^ k) hC1
    have e2 : B α < gaussNorm a α := (Finset.sup'_lt_iff _).2 fun k hk => by
      simp only [C2, Finset.mem_filter] at hk
      exact weight_lt_of_highIndex_lt hα hA ha (by omega)
    linarith
  have hgβ : A β - B β < 0 := by
    have e1 : gaussNorm a β ≤ B β := by
      rw [← show ‖a (lowIndex a β)‖ * β ^ lowIndex a β = gaussNorm a β from
        lowIndex_mem hβ hB ha]
      exact Finset.le_sup' (fun k => ‖a k‖ * β ^ k) hC2
    have e2 : A β < gaussNorm a β := (Finset.sup'_lt_iff _).2 fun k hk => by
      simp only [C1, Finset.mem_filter] at hk
      exact weight_lt_of_lt_lowIndex hβ hB ha (by omega)
    linarith
  obtain ⟨σ, hσ, hgσ⟩ := intermediate_value_Icc' hαβ hcont ⟨hgβ.le, hgα.le⟩
  simp only at hgσ
  have hσα : α < σ := lt_of_le_of_ne hσ.1 fun h => by subst h; linarith
  have hσβ : σ < β := lt_of_le_of_ne hσ.2 fun h => by subst h; linarith
  have hσ0 := hpos σ hσ
  have hcσ := hconv σ hσ
  have i1 := highIndex_le_lowIndex hα hσα hA hcσ ha
  have i2 := highIndex_le_lowIndex hσ0 hσβ hcσ hB ha
  have i3 := lowIndex_le_highIndex hσ0 hcσ ha
  have hLmem := lowIndex_mem hσ0 hcσ ha
  have hgauss : gaussNorm a σ ≤ max (A σ) (B σ) := by
    rw [← show ‖a (lowIndex a σ)‖ * σ ^ lowIndex a σ = gaussNorm a σ from hLmem]
    by_cases hk : lowIndex a σ ≤ n
    · exact (Finset.le_sup' (fun k => ‖a k‖ * σ ^ k) (s := C1)
        (by simp only [C1, C, Finset.mem_filter, Finset.mem_Icc]; omega)).trans (le_max_left _ _)
    · exact (Finset.le_sup' (fun k => ‖a k‖ * σ ^ k) (s := C2)
        (by simp only [C2, C, Finset.mem_filter, Finset.mem_Icc]; omega)).trans (le_max_right _ _)
  have hAσ : A σ = gaussNorm a σ := by
    have := hAle σ hσ; have := hBle σ hσ
    rcases le_total (A σ) (B σ) with h | h
    · rw [max_eq_right h] at hgauss; linarith
    · rw [max_eq_left h] at hgauss; linarith
  have hBσ : B σ = gaussNorm a σ := by linarith
  obtain ⟨k1, hk1, hk1e⟩ := Finset.exists_mem_eq_sup' ne1 fun k => ‖a k‖ * σ ^ k
  obtain ⟨k2, hk2, hk2e⟩ := Finset.exists_mem_eq_sup' ne2 fun k => ‖a k‖ * σ ^ k
  have d1 : k1 ∈ domSet a σ := by
    show ‖a k1‖ * σ ^ k1 = gaussNorm a σ
    rw [← hk1e]; exact hAσ
  have d2 : k2 ∈ domSet a σ := by
    show ‖a k2‖ * σ ^ k2 = gaussNorm a σ
    rw [← hk2e]; exact hBσ
  simp only [C1, C2, Finset.mem_filter] at hk1 hk2
  exact ⟨σ, hσ, (lowIndex_le hσ0 hcσ ha d1).trans hk1.2,
    lt_of_lt_of_le hk2.2 (le_highIndex hσ0 hcσ ha d2)⟩
end GroundTheory.PAdicHodge.Laurent

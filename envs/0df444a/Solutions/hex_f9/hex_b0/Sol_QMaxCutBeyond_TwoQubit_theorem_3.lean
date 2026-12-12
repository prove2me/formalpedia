-- Prove2me | solution 1 for QMaxCutBeyond.TwoQubit.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T02:11:43.795275+00:00
-- url     : https://prove2.me/submissions/0ad65d4e-0fc9-43eb-8351-bddffddfabaa

import Definitions.hex_1a.hex_95.Def_QMaxCutBeyond_TwoQubit_Setting
import Theorems.hex_65.hex_86.Thm_QMaxCutBeyond_TwoQubit_lemma_2
import Theorems.hex_c1.hex_0b.Thm_QMaxCutBeyond_TwoQubit_eq_26
import Theorems.hex_17.hex_c2.Thm_QMaxCutBeyond_TwoQubit_eq_27
import Theorems.hex_d4.hex_6d.Thm_QMaxCutBeyond_TwoQubit_weighted_eq_15

open QMaxCutBeyond.TwoQubit
noncomputable section
set_option maxHeartbeats 800000

private lemma basis_product {n : ℕ} (s : Config n) : IsOneTwoProduct (basisState s) := by
  refine ⟨id, (fun i t => if t = s i then 1 else 0), fun _ _ _ => 0,
    fun _ => rfl, ?_, ?_, ?_⟩
  · intro i _; obtain h|h := (show s i = 0 ∨ s i = 1 by omega) <;> simp [h]
  · simp
  · funext x
    by_cases h : x = s
    · simp [h, basisState, blockState]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      simp only [basisState, if_neg h, blockState, id_eq, if_true]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ φ : Config n → ℂ, IsOneTwoProduct φ ∧ ∀ ψ : Config n → ℂ, IsUnitState ψ →
      (11 / 20 : ℝ) * energy (hamiltonian G w) ψ ≤ energy (hamiltonian G w) φ := by
  obtain ⟨M, F, hMG, hFG, hM, hF, hs⟩ := lemma_2 G w hw
  obtain ⟨z, hz⟩ := eq_26 G w hw F hFG hF
  obtain ⟨φ, hφ, hbound⟩ := eq_27 G w hw M F hMG hFG hM hF hs
  let m := ∑ e ∈ M, w e
  let f := ∑ e ∈ F, w e
  let W := totalWeight G w
  let D := 2 * W + f + m
  let B := max (2 * f) (max (3 * m + W) ((4 * W + f + m) / 3))
  have hm : 0 ≤ m := Finset.sum_nonneg fun e _ => hw e
  have hf : 0 ≤ f := Finset.sum_nonneg fun e _ => hw e
  have hW : 0 ≤ W := Finset.sum_nonneg fun e _ => hw e
  have ha : 2 * f ≤ B := le_max_left .. 
  have hb : 3 * m + W ≤ B := (le_max_left ..).trans (le_max_right ..)
  have hc : (4 * W + f + m) / 3 ≤ B := (le_max_right ..).trans (le_max_right ..)
  have hratio : 11 / 20 * D ≤ B := by
    dsimp only [D]
    linarith only [ha, hb, hc]
  have hz0 := hf.trans hz
  by_cases hD : 0 < D
  · obtain ⟨χ, hχ, hχ₀, hχφ⟩ : ∃ χ, IsOneTwoProduct χ ∧
        0 ≤ energy (hamiltonian G w) χ ∧
        energy (hamiltonian G w) φ ≤ energy (hamiltonian G w) χ := by
      rcases le_total 0 (energy (hamiltonian G w) φ) with h|h
      · exact ⟨φ, hφ, h, le_rfl⟩
      · exact ⟨_, basis_product z, hz0, h.trans hz0⟩
    refine ⟨χ, hχ, ?_⟩
    intro ψ hψ
    rcases le_total (energy (hamiltonian G w) ψ) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h).trans hχ₀
    apply le_of_mul_le_mul_left _ hD
    rw [← mul_assoc, mul_comm D]
    exact (mul_le_mul_of_nonneg_right hratio h).trans
      ((hbound ψ hψ).trans (mul_le_mul_of_nonneg_left hχφ hD.le))
  · refine ⟨_, basis_product z, ?_⟩
    intro ψ hψ
    have hu := weighted_eq_15 G w hw ψ hψ
    rw [hs] at hu
    change _ ≤ W + _ * (m + f) at hu
    dsimp only [D] at hD
    linarith only [hu, hD, hz0]


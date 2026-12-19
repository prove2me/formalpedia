-- Prove2me | solution 1 for ChoresWMMS.wmms_search_interval
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:33:14.669493+00:00
-- url     : https://prove2.me/submissions/794694cb-2fb6-41aa-a87f-efb53013b475

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open Finset ChoresWMMS

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (I : Instance N M) (hI : I.Valid) (i j : N) (hj : ∀ k, I.w k ≤ I.w j) :
    I.w i * I.cost i univ / ∑ k, I.w k ≤ WMMS I i ∧
    WMMS I i ≤ I.w i * I.cost i univ / I.w j ∧
    I.w i * I.cost i univ / I.w j ≤ (Fintype.card N : ℝ) * (I.w i * I.cost i univ / ∑ k, I.w k) := by
  have hw : ∀ k, 0 < I.w k := hI.1
  have hv : ∀ k e, 0 ≤ I.v k e := hI.2
  have hS : 0 < ∑ k, I.w k := Finset.sum_pos (fun k _ => hw k) univ_nonempty
  have hC : 0 ≤ I.cost i univ := Finset.sum_nonneg fun e _ => hv i e
  have hcost_nn : ∀ S, 0 ≤ I.cost i S := fun S => Finset.sum_nonneg fun e _ => hv i e
  -- total cost splits over bundles
  have hsplit : ∀ B : M → N, ∑ k, I.cost i (bundle B k) = I.cost i univ := by
    intro B
    unfold Instance.cost bundle
    exact Finset.sum_fiberwise univ B (fun e => I.v i e)
  refine ⟨?_, ?_, ?_⟩
  · unfold WMMS
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt (hw i))
    apply Finset.le_inf'
    intro B _
    unfold unfairness
    set U := univ.sup' univ_nonempty fun k => I.cost i (bundle B k) / I.w k
    have hk : ∀ k, I.cost i (bundle B k) ≤ U * I.w k := by
      intro k
      have := Finset.le_sup' (fun k => I.cost i (bundle B k) / I.w k) (Finset.mem_univ k)
      rw [div_le_iff₀ (hw k)] at this; exact this
    rw [div_le_iff₀ hS, ← hsplit B, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hk k
  · unfold WMMS
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt (hw i))
    refine le_trans (Finset.inf'_le _ (Finset.mem_univ (fun _ : M => j))) ?_
    unfold unfairness
    apply Finset.sup'_le
    intro k _
    by_cases hkj : k = j
    · subst hkj
      have : bundle (fun _ : M => k) k = univ := by unfold bundle; simp
      rw [this]
    · have : bundle (fun _ : M => j) k = ∅ := by
        unfold bundle; ext e; simp [Ne.symm hkj]
      rw [this]
      simp only [Instance.cost, Finset.sum_empty, zero_div]
      exact div_nonneg hC (le_of_lt (hw j))
  · have hsum : ∑ k, I.w k ≤ (Fintype.card N : ℝ) * I.w j := by
      have := Finset.sum_le_sum (fun k (_ : k ∈ (univ : Finset N)) => hj k)
      simpa using this
    have hA : 0 ≤ I.w i * I.cost i univ := mul_nonneg (le_of_lt (hw i)) hC
    rw [mul_div_assoc', div_le_div_iff₀ (hw j) hS]
    calc I.w i * I.cost i univ * ∑ k, I.w k
        ≤ I.w i * I.cost i univ * ((Fintype.card N : ℝ) * I.w j) :=
          mul_le_mul_of_nonneg_left hsum hA
      _ = (Fintype.card N : ℝ) * (I.w i * I.cost i univ) * I.w j := by ring

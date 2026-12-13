-- Prove2me | solution 1 for MindUploadingTheory.binary_private_reconstruction_attained
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T05:27:00.894607+00:00
-- url     : https://prove2.me/submissions/c20b3cd2-e60a-4550-a110-58d5b6980b63

import Definitions.hex_37.hex_e9.Def_MUT_BinaryPrivacy
import Mathlib

theorem solution (ε δ : ℝ) (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    MindUploadingTheory.validBinaryChannel (MindUploadingTheory.binaryOptimalChannel ε δ) ∧
    MindUploadingTheory.binaryDifferentialPrivacy ε δ (MindUploadingTheory.binaryOptimalChannel ε δ) ∧
    MindUploadingTheory.binaryWorstError (MindUploadingTheory.binaryOptimalChannel ε δ) =
      (1 - δ) / (1 + Real.exp ε) := by
  have he : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hpos : 0 < 1 + Real.exp ε := by positivity
  have hcE : (1 - δ) / (1 + Real.exp ε) * (1 + Real.exp ε) = 1 - δ := by field_simp
  have c0 : 0 ≤ (1 - δ) / (1 + Real.exp ε) := div_nonneg (by linarith) hpos.le
  have hopt : ∀ b, MindUploadingTheory.binaryOptimalChannel ε δ b =
      if b then 1 - (1 - δ) / (1 + Real.exp ε) else (1 - δ) / (1 + Real.exp ε) := fun b => by
    unfold MindUploadingTheory.binaryOptimalChannel; rfl
  generalize (1 - δ) / (1 + Real.exp ε) = c at hcE c0 hopt ⊢
  generalize hEdef : Real.exp ε = E at he hpos hcE ⊢
  have c1 : c ≤ 1 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro input; rw [hopt]; cases input <;> simp <;> constructor <;> linarith
  · intro input other event
    have hev : event = ∅ ∨ event = {false} ∨ event = {true} ∨ event = {false, true} := by
      revert event; decide
    rcases hev with rfl | rfl | rfl | rfl <;> cases input <;> cases other <;>
      simp [MindUploadingTheory.binaryEventProbability, hopt, hEdef, Finset.sum_pair] <;>
      nlinarith
  · unfold MindUploadingTheory.binaryWorstError; rw [hopt, hopt]; simp

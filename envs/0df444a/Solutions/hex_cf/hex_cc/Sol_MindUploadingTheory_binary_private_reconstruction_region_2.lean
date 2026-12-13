-- Prove2me | solution 2 for MindUploadingTheory.binary_private_reconstruction_region
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T05:27:01.711985+00:00
-- url     : https://prove2.me/submissions/9dc352bc-d6dd-42b2-bd7f-85b3c48201ab

import Definitions.hex_37.hex_e9.Def_MUT_BinaryPrivacy
import Mathlib

theorem att_aux (ε δ : ℝ) (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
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


theorem lb_aux
    (ε δ : ℝ) (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (p : Bool → ℝ) (hp : MindUploadingTheory.validBinaryChannel p)
    (hpriv : MindUploadingTheory.binaryDifferentialPrivacy ε δ p) :
    (1 - δ) / (1 + Real.exp ε) ≤ MindUploadingTheory.binaryWorstError p := by
  have h := hpriv false true {false}
  simp [MindUploadingTheory.binaryEventProbability] at h
  have hpos : 0 < 1 + Real.exp ε := by positivity
  rw [div_le_iff₀ hpos]
  unfold MindUploadingTheory.binaryWorstError
  have he := Real.exp_pos ε
  by_contra hc
  rw [not_le] at hc
  have m1 := le_max_left (p false) (1 - p true)
  have m2 := le_max_right (p false) (1 - p true)
  set m := max (p false) (1 - p true)
  have hm : 0 ≤ m := le_trans (hp false).1 m1
  nlinarith [mul_le_mul_of_nonneg_left m2 he.le, mul_le_mul_of_nonneg_right m1 hpos.le]


theorem solution
    (ε δ β : ℝ) (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (∃ p : Bool → ℝ,
      MindUploadingTheory.validBinaryChannel p ∧ MindUploadingTheory.binaryDifferentialPrivacy ε δ p ∧
        MindUploadingTheory.binaryWorstError p ≤ β) ↔
      (1 - δ) / (1 + Real.exp ε) ≤ β := by
  constructor
  · rintro ⟨p, hp, hpriv, hβ⟩
    exact le_trans (lb_aux ε δ hε hδ0 hδ1 p hp hpriv) hβ
  · intro h
    obtain ⟨h1, h2, h3⟩ := att_aux ε δ hε hδ0 hδ1
    exact ⟨_, h1, h2, h3.le.trans h⟩

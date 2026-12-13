-- Prove2me | solution 1 for MindUploadingTheory.binary_private_reconstruction_region
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T05:23:53.305434+00:00
-- url     : https://prove2.me/submissions/40af628e-5e9c-4292-867d-d270069d0b2e

import Definitions.hex_37.hex_e9.Def_MUT_BinaryPrivacy

namespace MindUploadingTheory

theorem binary_private_reconstruction_region
    (ε δ β : ℝ) (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (∃ p : Bool → ℝ,
      validBinaryChannel p ∧ binaryDifferentialPrivacy ε δ p ∧
        binaryWorstError p ≤ β) ↔
      (1 - δ) / (1 + Real.exp ε) ≤ β := by
  have he : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hpos : 0 < 1 + Real.exp ε := by linarith
  constructor
  · rintro ⟨p, -, hp, hb⟩
    have h := hp false true {false}
    simp [binaryEventProbability] at h
    unfold binaryWorstError at hb
    have h1 : p false ≤ β := le_trans (le_max_left _ _) hb
    have h2 : 1 - p true ≤ β := le_trans (le_max_right _ _) hb
    rw [div_le_iff₀ hpos]
    nlinarith [Real.exp_pos ε]
  · intro hβ
    rw [div_le_iff₀ hpos] at hβ
    set c := (1 - δ) / (1 + Real.exp ε) with hc
    have hcm : c * (1 + Real.exp ε) = 1 - δ := by rw [hc]; field_simp
    have hc0 : 0 ≤ c := div_nonneg (by linarith) hpos.le
    have hc1 : c ≤ 1 := by nlinarith
    refine ⟨fun i => if i then 1 - c else c, ?_, ?_, ?_⟩
    · intro i; cases i <;> simp <;> constructor <;> linarith
    · intro x y ev
      have : ev = ∅ ∨ ev = {true} ∨ ev = {false} ∨ ev = {true, false} := by
        revert ev; decide
      rcases this with rfl | rfl | rfl | rfl <;> cases x <;> cases y <;>
        simp [binaryEventProbability] <;> nlinarith [Real.exp_pos ε]
    · unfold binaryWorstError
      have hcb : c ≤ β := by
        by_contra hh
        push Not at hh
        nlinarith
      simp
      exact hcb
end MindUploadingTheory

open MindUploadingTheory in
theorem solution
    (ε δ β : ℝ) (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (∃ p : Bool → ℝ,
      validBinaryChannel p ∧ binaryDifferentialPrivacy ε δ p ∧
        binaryWorstError p ≤ β) ↔
      (1 - δ) / (1 + Real.exp ε) ≤ β :=
  binary_private_reconstruction_region ε δ β hε hδ0 hδ1

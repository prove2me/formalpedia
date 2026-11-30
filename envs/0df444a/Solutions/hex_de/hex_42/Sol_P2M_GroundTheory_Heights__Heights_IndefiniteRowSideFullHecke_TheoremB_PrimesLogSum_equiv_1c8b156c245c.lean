-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_PrimesLogSum_equiv_1c8b156c245c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:54:19.565699+00:00
-- url     : https://prove2.me/submissions/5a853b8f-14ce-4841-8cbd-80eaf34ab538

import Mathlib
import Definitions.hex_78.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_RecordEigenInputs
import Definitions.hex_f3.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_ExampleLimitPolynomialHypothesis
import Definitions.hex_f8.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_ImportsBis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB.PrimesLogSum
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB.PrimesLogSum
theorem _root_.solution : NineStatements.PrimeLogSum.Statement ↔ PrimesLogSum.Statement := by
  constructor
  · rintro ⟨C, hC⟩
    have hC0 : 0 ≤ C := by
      have h := hC 2 le_rfl ∅ (by simp) (by simp)
      simp only [Finset.sum_empty, Nat.cast_ofNat] at h
      have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
      nlinarith
    refine ⟨C, fun B0 hB0 P hP hcard => ?_⟩
    have hfl : 2 ≤ ⌊B0⌋₊ := Nat.le_floor (by exact_mod_cast hB0)
    have hcard' : P.card ≤ ⌊B0⌋₊ := Nat.le_floor hcard
    have h := hC ⌊B0⌋₊ hfl P hP hcard'
    have hpos : (0 : ℝ) < ⌊B0⌋₊ := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hfl)
    have hlog : Real.log ⌊B0⌋₊ ≤ Real.log B0 := Real.log_le_log hpos (Nat.floor_le (by linarith))
    calc ∑ p ∈ P, Real.log p / ((p : ℝ) - 1) ≤ C * Real.log ⌊B0⌋₊ := h
      _ ≤ C * Real.log B0 := mul_le_mul_of_nonneg_left hlog hC0
  · rintro ⟨C, hC⟩
    refine ⟨C, fun B hB P hP hcard => ?_⟩
    exact hC B (by exact_mod_cast hB) P hP (by exact_mod_cast hcard)
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB.PrimesLogSum

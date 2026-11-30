-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.first_coefficient_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:44:58.748852+00:00
-- url     : https://prove2.me/submissions/b2a7bc48-72f4-457b-8c33-07e0a6907113

import Definitions.hex_15.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankDefs
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Theorems.hex_fa.hex_bd.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_apos
import Theorems.hex_98.hex_a7.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_p1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (h : Std C0 Cde CE1 CE2 1 X) (j : Fin (numSeg X.TT)) :
    (1 : ℝ) ≤ ((X.p ^ segG X.TT j : ℕ) : ℝ) ∧ ((X.p ^ segG X.TT j : ℕ) : ℝ) ≤ X.Q ∧
    (X.a : ℝ) - X.E0 C0 CE1 CE2 < ((X.p ^ segG X.TT j : ℕ) : ℝ) * (((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) + 1) ∧
    (X.a : ℝ) / (2 * X.Q) ≤ ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) := by
  have hdef : (X.seg C0 CE1 CE2 j).A0 X.p =
      ⌊((X.a : ℝ) - X.E0 C0 CE1 CE2) / ((X.p ^ segG X.TT j : ℕ) : ℝ)⌋ := rfl
  have hp1 := h.p1
  have hQj1 : (1 : ℝ) ≤ ((X.p ^ segG X.TT j : ℕ) : ℝ) := by
    push_cast
    exact one_le_pow₀ hp1
  have hQjQ : ((X.p ^ segG X.TT j : ℕ) : ℝ) ≤ X.Q := by
    push_cast
    exact pow_le_pow_right₀ hp1 (h.segB j).1
  have hQj0 : (0 : ℝ) < ((X.p ^ segG X.TT j : ℕ) : ℝ) := by linarith
  have hQ0 : 0 < X.Q := by linarith
  have ha := h.apos
  have hfl := Int.lt_floor_add_one (((X.a : ℝ) - X.E0 C0 CE1 CE2) / ((X.p ^ segG X.TT j : ℕ) : ℝ))
  rw [← hdef] at hfl
  have hEQ : X.E0 C0 CE1 CE2 + X.Q ≤ (X.a : ℝ) / 240 := by
    have h1 := h.N5
    have h2 := h.LaK
    have h3 := h.de6
    have h4 : X.E0 C0 CE1 CE2 / X.a + X.Q / X.a ≤ 1 / 240 := by
      have : 40 * (X.N1 * X.La C0 / X.k) ≤ X.de C0 Cde := by
        have e : 40 * (X.N1 * X.La C0 / X.k) = 40 * X.N1 * X.La C0 / X.k := by ring
        rw [e]; exact h2
      linarith
    rw [← add_div, div_le_iff₀ ha] at h4
    linarith
  refine ⟨hQj1, hQjQ, ?_, ?_⟩
  · rw [div_lt_iff₀ hQj0] at hfl
    linarith
  · have hE := h.E0nn
    have h3 : ((X.a : ℝ) - X.E0 C0 CE1 CE2) / X.Q ≤
        ((X.a : ℝ) - X.E0 C0 CE1 CE2) / ((X.p ^ segG X.TT j : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (by linarith) hQj0 hQjQ
    have h4 : (X.a : ℝ) / (2 * X.Q) + 1 ≤ ((X.a : ℝ) - X.E0 C0 CE1 CE2) / X.Q := by
      rw [le_div_iff₀ hQ0]
      have e : ((X.a : ℝ) / (2 * X.Q) + 1) * X.Q = (X.a : ℝ) / 2 + X.Q := by field_simp
      rw [e]
      linarith
    linarith
end Formalism.MainNotions.ColumnSystems.Pf

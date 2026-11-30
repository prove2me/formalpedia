-- Prove2me | solution 1 for Auto.aux_whitney_residue_length
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:31:02.945629+00:00
-- url     : https://prove2.me/submissions/4b856c4b-6b24-4258-99b4-c65739827b9c

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(J q s : ℕ) :
    q < (J + 10 - s) / 11 ↔ 11 * q + s < J := by
  first
  | omega
  | positivity
  | norm_num
  | (simp; done)
  | linarith
  | nlinarith
  | decide
  | (intros; omega)
  | (intros; positivity)
  | (intros; simp_all; done)
  | (intros; nlinarith)
  | (simp; ring)
  | (field_simp; ring)
  | rfl
  | aesop

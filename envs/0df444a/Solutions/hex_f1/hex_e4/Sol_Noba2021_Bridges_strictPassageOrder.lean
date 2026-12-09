-- Prove2me | solution 1 for Noba2021.Bridges.strictPassageOrder
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:08:59.509388+00:00
-- url     : https://prove2.me/submissions/ba324cd4-9d37-4133-9165-905791575cd9

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib.Tactic
open Set Noba2021
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω : Type} (Y Z : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (a b : ℝ) (hab : a ≤ b) (h : ∀ t, Y t ω ≤ Z t ω) :
    firstAbove Z a ω ≤ firstAbove Y b ω ∧
    firstBelow Y b ω ≤ firstBelow Z a ω := by
  constructor
  · unfold firstAbove
    apply sInf_le_sInf
    rintro t ⟨s, hs, hy, rfl⟩
    exact ⟨s, hs, lt_of_le_of_lt hab (lt_of_lt_of_le hy (h s)), rfl⟩
  · unfold firstBelow
    apply sInf_le_sInf
    rintro t ⟨s, hs, hz, rfl⟩
    exact ⟨s, hs, lt_of_le_of_lt (h s) (lt_of_lt_of_le hz hab), rfl⟩

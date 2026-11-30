-- Prove2me | solution 1 for iSup_min_nat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:16:03.205124+00:00
-- url     : https://prove2.me/submissions/9e663ffa-d941-40f0-9fe8-d979c8077845

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Definitions.hex_a7.hex_50.Def_Isoperimetric_Basic

set_option autoImplicit false

theorem _root_.solution (a : ENNReal) : ⨆ (n : ℕ), min a n = a := by
  apply iSup_eq_of_forall_le_of_forall_lt_exists_gt (by simp)
  intro w hw
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (hw.trans_le le_top).ne
  exact ⟨n, by simp_all⟩

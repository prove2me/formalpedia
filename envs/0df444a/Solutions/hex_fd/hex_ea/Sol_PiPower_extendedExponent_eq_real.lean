-- Prove2me | solution 1 for PiPower.extendedExponent_eq_real
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:39:04.815135+00:00
-- url     : https://prove2.me/submissions/4ef73edf-8355-4696-b609-6197a1003b7b

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Theorems.hex_74.hex_c0.Thm_PiNormality_RestrictedExponent_one_mem

open Filter
open scoped Topology BigOperators
open PiNormality PiPower
theorem solution {x : ℝ} {b : ℕ} (hb : 0 < b)
    (hbdd : BddAbove (PiNormality.RestrictedExponent.approximationExponents b x)) :
    extendedExponent b x = (PiNormality.RestrictedExponent.exponent b x : EReal) := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨a,ha,rfl⟩
    exact EReal.coe_le_coe_iff.mpr (le_csSup hbdd ha)
  · by_contra! h
    obtain ⟨r,h₁,h₂⟩ := EReal.exists_rat_btwn_of_lt h
    have hh : PiNormality.RestrictedExponent.exponent b x ≤ (r:ℝ) := by
      apply csSup_le ⟨1, PiNormality.RestrictedExponent.one_mem hb x⟩
      intro a ha
      apply EReal.coe_le_coe_iff.mp
      exact (show (a:EReal) ≤ extendedExponent b x from le_sSup ⟨a,ha,rfl⟩).trans h₁.le
    exact h₂.not_ge (EReal.coe_le_coe_iff.mpr hh)

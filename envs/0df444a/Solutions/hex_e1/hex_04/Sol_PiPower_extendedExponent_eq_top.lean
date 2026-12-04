-- Prove2me | solution 1 for PiPower.extendedExponent_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:34:31.665486+00:00
-- url     : https://prove2.me/submissions/ffec12c9-cd5e-4600-af26-2df197a49224

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation

open Filter
open scoped Topology BigOperators
open PiNormality PiPower
theorem solution {x : ℝ} {b : ℕ}
    (hbdd : ¬ BddAbove (PiNormality.RestrictedExponent.approximationExponents b x)) :
    extendedExponent b x = ⊤ := by
  by_contra h
  obtain ⟨r,h₁,_⟩ := EReal.exists_rat_btwn_of_lt (lt_top_iff_ne_top.mpr h)
  apply hbdd
  refine ⟨(r:ℝ), ?_⟩
  intro a ha
  exact EReal.coe_le_coe_iff.mp ((show (a:EReal) ≤ extendedExponent b x from
    le_sSup ⟨a,ha,rfl⟩).trans h₁.le)

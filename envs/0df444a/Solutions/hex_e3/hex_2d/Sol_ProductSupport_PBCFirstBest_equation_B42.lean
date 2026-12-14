-- Prove2me | solution 1 for ProductSupport.PBCFirstBest.equation_B42
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:42:05.1478+00:00
-- url     : https://prove2.me/submissions/d7c5f493-2c24-47b6-be4a-8d69154dd3db

import Mathlib
import Definitions.hex_4b.hex_c5.Def_ProductSupport_PBCFirstBest_Model

open ProductSupport.PBCFirstBest

theorem solution (P : Params) (hS : P.Standing) (muL muH : ℝ)
    (hmuL : 0 < muL) (hmuH : 0 < muH)
    (hneL : muL ≠ P.lamL) (hneH : muH ≠ P.lamH) :
    (custPayoff P P.lamH ⟨vBinding P P.lamH P.MH muH, muH⟩ -
      custPayoff P P.lamH ⟨vBinding P P.lamL P.ML muL, muL⟩ =
      P.MH + P.ML * (-P.lamH + muL) / (P.lamL - muL)) ∧
    (custPayoff P P.lamH ⟨vBinding P P.lamL P.ML muL, muL⟩ ≤
      custPayoff P P.lamH ⟨vBinding P P.lamH P.MH muH, muH⟩ ↔
      0 ≤ P.MH + P.ML * (-P.lamH + muL) / (P.lamL - muL)) := by
  clear hS -- The identity only needs the nonzero denominators.
  have own : custPayoff P P.lamH ⟨vBinding P P.lamH P.MH muH, muH⟩ = P.MH := by
    simp only [custPayoff, vBinding, uptime]
    field_simp [hmuH.ne', sub_ne_zero.mpr hneH.symm]
    ring
  have mimic : custPayoff P P.lamH ⟨vBinding P P.lamL P.ML muL, muL⟩ =
      -(P.ML * (-P.lamH + muL) / (P.lamL - muL)) := by
    simp only [custPayoff, vBinding, uptime]
    field_simp [hmuL.ne', sub_ne_zero.mpr hneL.symm]
    ring
  rw [own, mimic, ← sub_nonneg, sub_neg_eq_add]
  exact ⟨rfl, Iff.rfl⟩

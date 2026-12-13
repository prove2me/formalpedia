-- Prove2me | Theorems.hex_04.hex_92.Thm_RefractedLevy2010_Bridges_strictClockOuterContinuity
-- name    : RefractedLevy2010.Bridges.strictClockOuterContinuity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:01:30.969184+00:00
-- url     : https://prove2.me/theorems/04922980-d88e-5194-820b-8b1835224ccf
-- title:
--   A strict band barrier can be approached from outside
-- statement:
--   A strict witness is still strict for all sufficiently nearby outside levels. The monotone limit is the original clock.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.strictClockOuterContinuity {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω) (l a : ℝ)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hAnti : Antitone ε)
    (hLim : Tendsto ε atTop (𝓝 0)) :
    Antitone (fun n => lower U (l-ε n) ω) ∧
    Antitone (fun n => upper U (a+ε n) ω) ∧
    (⨅ n,lower U (l-ε n) ω) = lower U l ω ∧
    (⨅ n,upper U (a+ε n) ω) = upper U a ω  := by sorry

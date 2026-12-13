-- Prove2me | Theorems.hex_3a.hex_56.Thm_RefractedLevy2010_Bridges_outerBandClockLimit
-- name    : RefractedLevy2010.Bridges.outerBandClockLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:56:45.977435+00:00
-- url     : https://prove2.me/theorems/3a56caba-64ca-562d-a810-51e773b125b3
-- title:
--   Outward perturbation returns the exact strict band clock
-- statement:
--   Outward perturbation returns the exact strict band clock.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open Set Filter RefractedLevy2010
open scoped ENNReal NNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.outerBandClockLimit {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (l a : ℝ)
    (ε : ℕ → ℝ) (hε : ∀ n,0≤ε n) (hA : Antitone ε) (hL : Tendsto ε atTop (𝓝 0)) :
    ∀ ω,Tendsto (fun n => min (lower U (l-ε n) ω) (upper U (a+ε n) ω)) atTop
      (𝓝 (min (lower U l ω) (upper U a ω)))  := by sorry

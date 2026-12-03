-- Prove2me | solution 1 for KarimiPL.Rel.rsi_of_wsc
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:11:51.013664+00:00
-- url     : https://prove2.me/submissions/a8bede4a-2b79-41b5-b2ec-d8e918df34df

import Mathlib
import Definitions.hex_e2.hex_77.Def_ShiOptrates_FunctionClass
import Definitions.hex_95.hex_4b.Def_KarimiPL_Rel_Conditions

open KarimiPL.Rel

theorem solution {d : ℕ} (f : E d → ℝ) (p : E d → E d) (hp : IsProjSel f p)
    (μ : ℝ) (hμ : 0 < μ) (hWSC : WSC f p μ) :
    RSI f p (μ / 2) := by
  intro x
  have hmin : f (p x) ≤ f x := (hp x).1 x
  have hw := hWSC x
  rw [inner_sub_right] at hw ⊢
  linarith

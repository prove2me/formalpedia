-- Prove2me | solution 1 for AirrW2StarMonogamy.uniform_point_in_star_body
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-18T18:54:24.174009+00:00
-- url     : https://prove2.me/submissions/91e891bd-4cda-4c98-b111-f58edbf61afd

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Definitions.hex_1c.hex_dd.Def_AirrW2StarMonogamy

open Finset
open AirrW2StarMonogamy

theorem solution (k : ℕ) (hk : 1 ≤ k) :
    InStarMonogamyBody (fun _ : Fin k => ((k : ℝ) + 1) / (2 * (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  set a : ℝ := Real.sqrt (((k : ℝ) + 1) / (2 * (k : ℝ)))
  have ha_nonneg : 0 ≤ a := Real.sqrt_nonneg _
  have ha_sq : a ^ 2 = ((k : ℝ) + 1) / (2 * (k : ℝ)) := by
    exact Real.sq_sqrt (by positivity)
  constructor
  · intro _; positivity
  · refine ⟨(k : ℝ) * a / ((k : ℝ) + 1), by positivity, ?_⟩
    have hsub : 0 ≤ a - (k : ℝ) * a / ((k : ℝ) + 1) := by
      have hle : (k : ℝ) * a / ((k : ℝ) + 1) ≤ a := by
        rw [div_le_iff₀ hk1_pos]
        nlinarith
      linarith
    have hmax : max (Real.sqrt (((k : ℝ) + 1) / (2 * (k : ℝ))) - (k : ℝ) * a / ((k : ℝ) + 1)) 0 =
        a - (k : ℝ) * a / ((k : ℝ) + 1) := by
      change max (a - (k : ℝ) * a / ((k : ℝ) + 1)) 0 = a - (k : ℝ) * a / ((k : ℝ) + 1)
      exact max_eq_left hsub
    simp only [hmax, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hEq : ((k : ℝ) * a / ((k : ℝ) + 1)) ^ 2 + (k : ℝ) * (a - (k : ℝ) * a / ((k : ℝ) + 1)) ^ 2 =
        a ^ 2 * ((k : ℝ) / ((k : ℝ) + 1)) := by
      field_simp
      ring
    rw [hEq, ha_sq]
    field_simp
    linarith

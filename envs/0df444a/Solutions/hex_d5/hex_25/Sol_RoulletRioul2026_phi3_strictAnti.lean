-- Prove2me | solution 1 for RoulletRioul2026.phi3_strictAnti
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T18:16:36.346604+00:00
-- url     : https://prove2.me/submissions/1e630697-aa43-4a1c-8c93-614e07cd6bef

import Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace RoulletRioul2026

open Real Set Filter Topology


theorem sum_zmod3 (f : ZMod 3 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 := Fin.sum_univ_three f

theorem phi3_eq : phi3 = fun s => negMulLog ((1 + 2 * s) / 3) + 2 * negMulLog ((1 - s) / 3) := by
  funext s
  simp (config := {decide := true}) only [phi3, ent, sum_zmod3, symDist, if_true, if_false]
  ring

theorem deriv_phi3 (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt phi3 (-(2 / 3 * log ((1 + 2 * s) / (1 - s)))) s := by
  obtain ⟨h0, h1⟩ := hs
  have ha : (1 + 2 * s) / 3 ≠ 0 := by positivity
  have hb : (1 - s) / 3 ≠ 0 := by
    have : 0 < 1 - s := by linarith
    positivity
  have d1 : HasDerivAt (fun u : ℝ => (1 + 2 * u) / 3) (2 / 3) s := by
    have := ((hasDerivAt_id s).const_mul 2).const_add 1 |>.div_const 3
    simpa using this
  have d2 : HasDerivAt (fun u : ℝ => (1 - u) / 3) (-1 / 3) s := by
    have := ((hasDerivAt_id s).const_sub 1).div_const 3
    simpa using this
  have e1 := (Real.hasDerivAt_negMulLog ha).comp s d1
  have e2 := ((Real.hasDerivAt_negMulLog hb).comp s d2).const_mul 2
  rw [phi3_eq]
  refine (e1.add e2).congr_deriv ?_
  rw [show (1 + 2 * s) / (1 - s) = ((1 + 2 * s) / 3) / ((1 - s) / 3) by field_simp,
    Real.log_div ha hb]
  ring


theorem phi3_continuous : Continuous phi3 := by
  rw [phi3_eq]; fun_prop

theorem phi3_strictAnti_arch : StrictAntiOn phi3 (Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 1) phi3_continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(deriv_phi3 x hx).deriv]
  obtain ⟨a, b⟩ := hx
  have hden : 0 < 1 - x := by linarith
  have hlog : 0 < log ((1 + 2 * x) / (1 - x)) := by
    apply Real.log_pos
    rw [one_lt_div hden]; linarith
  linarith


end RoulletRioul2026

open Real Set Filter Topology

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open RoulletRioul2026 in
theorem solution : StrictAntiOn phi3 (Icc 0 1) := by
  apply RoulletRioul2026.phi3_strictAnti_arch <;> assumption

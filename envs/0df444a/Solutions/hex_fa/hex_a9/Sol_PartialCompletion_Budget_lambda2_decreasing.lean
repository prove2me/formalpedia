-- Prove2me | solution 1 for PartialCompletion.Budget.lambda2_decreasing
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:24:23.418512+00:00
-- url     : https://prove2.me/submissions/168addbb-da0b-46b8-b887-2213929cdfd4

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_35.hex_54.Def_PartialCompletion_Budget_Model

set_option autoImplicit false

noncomputable section

namespace PartialCompletion.Budget

private lemma cost_pos (M : Model) (hM : M.Standing) (x : ℝ) (hx : 1 ≤ x) :
    0 < M.g x := by
  have hmono : StrictMonoOn M.g (Set.Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 1)
    · intro y hy
      exact (hM.hasDerivAt_g y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [(hM.hasDerivAt_g y (interior_subset hy)).deriv]
      exact hM.g'_pos y (interior_subset hy)
  exact lt_of_lt_of_le hM.g_one_pos (hmono.monotoneOn (by simp) hx hx)

private def lambdaDerivative (M : Model) (B x : ℝ) : ℝ :=
  -(M.θ * M.g x * (2 * M.g' x + x * M.g'' x)) /
      (4 * x ^ 3 * (M.g' x) ^ 2) -
    (2 * M.β * B * M.g' x) / (M.g x) ^ 2

private lemma hasDerivAt_lambda (M : Model) (hM : M.Standing) (B x : ℝ)
    (hx : 1 ≤ x) : HasDerivAt (Λ2 M B) (lambdaDerivative M B x) x := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hxne : x ≠ 0 := ne_of_gt hxpos
  have hgpos := cost_pos M hM x hx
  have hgne : M.g x ≠ 0 := ne_of_gt hgpos
  have hgpne : M.g' x ≠ 0 := ne_of_gt (hM.g'_pos x hx)
  have hg := hM.hasDerivAt_g x hx
  have hgp := hM.hasDerivAt_g' x hx
  have hn := hasDerivAt_id x
  have hden : 4 * x ^ 2 * M.g' x ≠ 0 := by positivity
  have hnum := (hg.add (hn.mul hgp)).const_mul M.θ
  have hdenom := ((hn.pow 2).const_mul 4).mul hgp
  have hfirst := hnum.div hdenom hden
  have hsecond := ((hasDerivAt_const x (1 : ℝ)).sub
    ((hasDerivAt_const x B).div hg hgne)).const_mul (2 * M.β)
  convert! hfirst.sub hsecond using 1 <;>
    first
    | rfl
    | (dsimp [Λ2, lambdaDerivative]
       field_simp [hxne, hgpne, hgne]
       ring)

private lemma lambdaDerivative_neg (M : Model) (hM : M.Standing) (B x : ℝ)
    (hB : 0 ≤ B) (hx : 1 ≤ x) : lambdaDerivative M B x < 0 := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hgpos := cost_pos M hM x hx
  have hgppos := hM.g'_pos x hx
  have hgppnonneg := hM.g''_nonneg x hx
  have hθ := hM.θ_pos
  have hβ := hM.β_pos
  have hfirst : 0 < (M.θ * M.g x * (2 * M.g' x + x * M.g'' x)) /
      (4 * x ^ 3 * (M.g' x) ^ 2) := by positivity
  have hsecond : 0 ≤ (2 * M.β * B * M.g' x) / (M.g x) ^ 2 := by positivity
  unfold lambdaDerivative
  rw [neg_div]
  linarith

end PartialCompletion.Budget

open PartialCompletion.Budget

theorem solution (M : Model) (hM : M.Standing) (B : ℝ) (hB : 0 ≤ B) :
    StrictAntiOn (Λ2 M B) (Set.Ici 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 1)
  · intro x hx
    exact (hasDerivAt_lambda M hM B x hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : 1 ≤ x := interior_subset hx
    rw [(hasDerivAt_lambda M hM B x hx').deriv]
    exact lambdaDerivative_neg M hM B x hB hx'

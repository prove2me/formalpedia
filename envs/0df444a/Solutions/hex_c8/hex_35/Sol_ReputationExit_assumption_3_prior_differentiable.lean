-- Prove2me | solution 1 for ReputationExit.assumption_3_prior_differentiable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:36:08.389847+00:00
-- url     : https://prove2.me/submissions/04650460-ddd9-4ba2-a9d1-de8d9eab74db

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false



namespace ReputationExit.APDAux

open ReputationExit MeasureTheory Set Filter Topology

theorem main (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    (hqd : Differentiable ℝ G.q) :
    Differentiable ℝ G.p ∧ Differentiable ℝ (fun θ => Real.log (G.p θ)) := by
  obtain ⟨-, -, hqpos, hppos, -, -, -, -, -, -, -, -, -, hpost, hdiff, -⟩ := hA3
  have hp : Differentiable ℝ G.p := by
    intro θ0
    set x : ℝ := θ0
    set Z : ℝ := ∫ t, G.postWeight ς x t with hZ
    have hZ0 : Z ≠ 0 := by
      intro h0
      have := hpost x θ0
      unfold RegimeGame.postDensity at this
      rw [← hZ, h0, div_zero] at this
      exact lt_irrefl _ this
    have heq : G.p = fun θ => G.postDensity ς x θ * Z / G.q ((x - θ) / ς) := by
      funext θ
      unfold RegimeGame.postDensity
      rw [← hZ]
      unfold RegimeGame.postWeight
      have hq := (hqpos ((x - θ) / ς)).ne'
      field_simp
    rw [heq]
    have hin : DifferentiableAt ℝ (fun θ => (x - θ) / ς) θ0 :=
      ((differentiableAt_const x).sub differentiableAt_id).div_const ς
    have hqc : DifferentiableAt ℝ (fun θ => G.q ((x - θ) / ς)) θ0 :=
      (hqd ((x - θ0) / ς)).comp θ0 hin
    exact ((hdiff x θ0).mul_const Z).div hqc (hqpos _).ne'
  exact ⟨hp, fun θ => (hp θ).log (hppos θ).ne'⟩

end ReputationExit.APDAux


open MeasureTheory Set Filter Topology ReputationExit in
theorem solution (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    (hqd : Differentiable ℝ G.q) :
    Differentiable ℝ G.p ∧ Differentiable ℝ (fun θ => Real.log (G.p θ)) :=
  ReputationExit.APDAux.main G hς hA3 hqd

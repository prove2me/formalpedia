-- Prove2me | Theorems.hex_19.hex_35.Thm_DeGiorgi_sobolev_chain_rule_unitBall
-- name    : DeGiorgi.sobolev_chain_rule_unitBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:53:42.165629+00:00
-- url     : https://prove2.me/theorems/19359905-cd4e-5851-aabf-2393909f00f1
-- title:
--   De Giorgi: sobolev chain rule unit Ball
-- statement:
--   The De Giorgi construction uses the sobolev chain rule unit Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevChainRule.lean#L301-L532
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevChainRule.lean#L301-L532

import Definitions.hex_30.hex_6c.Def_DeGiorgi_UnitBallApproximation
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Definitions.hex_86.hex_39.Def_DeGiorgi_SobolevChainRule
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Manifold
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
set_option maxHeartbeats 800000

theorem DeGiorgi.sobolev_chain_rule_unitBall
    {u : E → ℝ}
    (hw : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (i : Fin d)
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : Φ 0 = 0)
    (hΦ'_bdd : ∃ M, ∀ t, |deriv Φ t| ≤ M) :
    HasWeakPartialDeriv' (d := d) i
      (fun x => deriv Φ (u x) * hw.weakGrad x i)
      (fun x => Φ (u x))
      (Metric.ball (0 : E) 1) := by sorry

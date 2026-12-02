-- Prove2me | Theorems.hex_27.hex_89.Thm_DeGiorgi_superEtaWitness_grad
-- name    : DeGiorgi.superEtaWitness_grad
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:06:33.891338+00:00
-- url     : https://prove2.me/theorems/2789e85d-8feb-5886-a35e-6f4038628fae
-- title:
--   De Giorgi: super Eta Witness grad
-- statement:
--   The De Giorgi construction uses the super Eta Witness grad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L748-L759
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L748-L759

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
omit [NeZero d]

theorem DeGiorgi.superEtaWitness_grad
    {η : E → ℝ} {s : ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s)
    (x : E) (i : Fin d) :
    (superEtaWitness (d := d) (η := η) (s := s) hη hη_sub_ball).weakGrad x i =
      (fderiv ℝ η x) (EuclideanSpace.single i 1) := by sorry

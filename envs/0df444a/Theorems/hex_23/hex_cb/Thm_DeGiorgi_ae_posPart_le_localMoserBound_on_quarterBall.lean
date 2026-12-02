-- Prove2me | Theorems.hex_23.hex_cb.Thm_DeGiorgi_ae_posPart_le_localMoserBound_on_quarterBall
-- name    : DeGiorgi.ae_posPart_le_localMoserBound_on_quarterBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:52:25.770339+00:00
-- url     : https://prove2.me/theorems/23cb31e4-7426-5065-b060-446141ba1fea
-- title:
--   De Giorgi: ae pos Part le local Moser Bound on quarter Ball
-- statement:
--   The De Giorgi construction uses the ae pos Part le local Moser Bound on quarter Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/LocalBounds.lean#L396-L495
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/LocalBounds.lean#L396-L495

import Definitions.hex_03.hex_b3.Def_DeGiorgi_Harnack
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Topology.Order.Lattice
import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))

theorem DeGiorgi.ae_posPart_le_localMoserBound_on_quarterBall
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hsol : IsSolution A.1 u)
    (hInt : IntegrableOn (fun z => |u z| ^ p₀) (Metric.ball (0 : E) 1) volume)
    {x : E} (hx : x ∈ Metric.ball (0 : E) (1 / 2 : ℝ)) :
    ∀ᵐ z ∂ ballMeasure x (1 / 4 : ℝ),
      max (u z) 0 ≤ localMoserPrefactor (d := d) p₀ * moserHolderNorm A u p₀ := by sorry

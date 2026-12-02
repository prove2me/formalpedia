-- Prove2me | solution 1 for DeGiorgi.posPartIntegral_le_absIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:54:04.387157+00:00
-- url     : https://prove2.me/submissions/dde39001-28c6-4202-81a6-0e8fcc375da9

import Definitions.hex_03.hex_b3.Def_DeGiorgi_Harnack
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Topology.Order.Lattice
import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Theorems.hex_fe.hex_31.Thm_DeGiorgi_abs_posPart_rpow_le_abs_rpow
import Theorems.hex_fc.hex_ec.Thm_DeGiorgi_integrableOn_posPart_pow_of_integrableOn_abs_pow

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {s : Set E} {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hu_aesm : AEStronglyMeasurable u (volume.restrict s))
    (hInt : IntegrableOn (fun z => |u z| ^ p₀) s volume) :
    ∫ z in s, |max (u z) 0| ^ p₀ ∂volume ≤
      ∫ z in s, |u z| ^ p₀ ∂volume := by
  have hleft :
      IntegrableOn (fun z => |max (u z) 0| ^ p₀) s volume :=
    integrableOn_posPart_pow_of_integrableOn_abs_pow
      (u := u) (s := s) (p₀ := p₀) (lt_trans zero_lt_one hp₀) hu_aesm hInt
  have hmono :
      ∀ᵐ z ∂ volume.restrict s, |max (u z) 0| ^ p₀ ≤ |u z| ^ p₀ := by
    filter_upwards with z
    exact abs_posPart_rpow_le_abs_rpow (u := u) (lt_trans zero_lt_one hp₀) z
  exact integral_mono_ae hleft hInt hmono
end DeGiorgi

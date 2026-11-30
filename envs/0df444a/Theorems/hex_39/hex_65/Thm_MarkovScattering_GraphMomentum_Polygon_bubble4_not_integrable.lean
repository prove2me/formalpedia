-- Prove2me | Theorems.hex_39.hex_65.Thm_MarkovScattering_GraphMomentum_Polygon_bubble4_not_integrable
-- name    : MarkovScattering.GraphMomentum.Polygon.bubble4_not_integrable
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:23:27.135584+00:00
-- url     : https://prove2.me/theorems/3965d013-d8a1-5150-976b-1fae7b4a7c27
-- title:
--   Ultraviolet divergence of the massive Euclidean scalar bubble in four dimensions
-- statement:
--   Let a,b>0 and let s,t be arbitrary fixed shifts in ℝ⁴. The positive integrand [(a²+Σⱼ(kⱼ+sⱼ)²)(b²+Σⱼ(kⱼ+tⱼ)²)]⁻¹ is not Lebesgue integrable over k∈ℝ⁴.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/GraphMomentumBubbleDivergence.lean#L61-L88

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false
open MeasureTheory Set
noncomputable section

theorem MarkovScattering.GraphMomentum.Polygon.bubble4_not_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (s t : Fin 4 → ℝ) :
    ¬ Integrable (fun k : Fin 4 → ℝ =>
      (a^2 + ∑ j, (k j+s j)^2)⁻¹ * (b^2 + ∑ j, (k j+t j)^2)⁻¹) := by sorry

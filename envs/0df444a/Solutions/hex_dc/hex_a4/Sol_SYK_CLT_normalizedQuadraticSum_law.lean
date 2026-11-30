-- Prove2me | solution 1 for SYK.CLT.normalizedQuadraticSum_law
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:11:08.329948+00:00
-- url     : https://prove2.me/submissions/540589a3-5446-4120-a2e4-b3958ac2baca

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
public import Theorems.hex_11.hex_52.Thm_SYK_CLT_normalizedQuadraticSum_measurable
attribute [local fun_prop] SYK.CLT.normalizedQuadraticSum_measurable

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
theorem _root_.solution (N q : ℕ) :
    (standardGaussianMeasure N q).map (normalizedQuadraticSum N q) =
    (gaussianCouplings (InteractionIndex N q)).map (fun g =>
      (Real.sqrt (Fintype.card (InteractionIndex N q) : ℝ))⁻¹ *
        ∑ i : InteractionIndex N q, centeredGaussianSquare (g i)) := by
  unfold standardGaussianMeasure GaussianConcentration.standardGaussianMeasureOnEuclidean
  rw [Measure.map_map (normalizedQuadraticSum_measurable N q)
    (WithLp.measurable_toLp 2 (InteractionIndex N q → ℝ))]
  change (gaussianCouplings (InteractionIndex N q)).map
    (normalizedQuadraticSum N q ∘ WithLp.toLp 2) = _
  congr 1
end SYK.CLT

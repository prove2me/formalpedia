-- Prove2me | Theorems.hex_2e.hex_e7.Thm_Young_eLpNorm_convolution_count_le
-- name    : Young.eLpNorm_convolution_count_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:10.957823+00:00
-- url     : https://prove2.me/theorems/2ee7253d-a969-5235-8a0c-9eeb296140bb
-- title:
--   Young's convolution inequality, discrete form
-- statement:
--   **Young's convolution inequality, discrete form**: on a countable discrete additive group with counting measure (for instance $\mathbb Z$, $\mathbb Zⁿ$ or $ZMod q$), with $1 \le  p, q, r$ and $1/p + 1/q = 1/r + 1$, the $\ell ^r$ norm of $x \mapsto  \sum  y, f y * g (x - y)$ is at most $\|f\|_{\ell ^p} \|g\|_{\ell ^q}$.
--
--   **Role.** Young's convolution inequality in the form used in the ErdosMath repository. The proof is the Carleson project's (https://github.com/fpvandoorn/carleson, Apache 2.0); this file restates it for scalar-valued functions and derives the discrete case.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Convolution.lean#L46-L57

import Definitions.hex_39.hex_02.Def_Young_Carleson_Data_ENNReal
import Definitions.hex_01.hex_e8.Def_Young_Carleson_ENorm
import Definitions.hex_bd.hex_83.Def_Young_Carleson_MeasureTheory_Integral_Periodic
import Definitions.hex_f0.hex_9d.Def_Young_Carleson_MeasureTheory_Measure_Haar_Unique
import Definitions.hex_e8.hex_98.Def_Young_Carleson_Misc
import Definitions.hex_ad.hex_fe.Def_Young_Convolution
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Analysis.Fourier.AddCircle

open MeasureTheory ENNReal
open scoped Convolution
open Young
variable {𝕜 : Type*} [RCLike 𝕜]
  {G : Type*} [MeasurableSpace G] [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
  {μ : Measure G} [μ.IsAddHaarMeasure] [μ.IsAddRightInvariant]

theorem Young.eLpNorm_convolution_count_le {H : Type*} [MeasurableSpace H] [AddGroup H]
    [TopologicalSpace H] [DiscreteTopology H] [Countable H] [MeasurableSingletonClass H]
    [BorelSpace H] {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹ + 1) (f g : H → 𝕜) :
    eLpNorm (f ⋆[ContinuousLinearMap.mul 𝕜 𝕜, Measure.count] g) r Measure.count ≤
      eLpNorm f p Measure.count * eLpNorm g q Measure.count := by sorry

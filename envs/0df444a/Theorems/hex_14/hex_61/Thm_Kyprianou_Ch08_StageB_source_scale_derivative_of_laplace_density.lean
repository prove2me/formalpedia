-- Prove2me | Theorems.hex_14.hex_61.Thm_Kyprianou_Ch08_StageB_source_scale_derivative_of_laplace_density
-- name    : Kyprianou.Ch08.StageB.source_scale_derivative_of_laplace_density
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:38:05.740622+00:00
-- url     : https://prove2.me/theorems/146137c7-8762-58e7-8d56-991bddb2f323
-- title:
--   Reconstructing the zero-scale derivative from a continuous Laplace density
-- statement:
--   Let W be the zero-scale function and let G be a nonnegative continuous function on the nonnegative half-line. Suppose its Laplace transform at every real β above the largest zero-level root Φ(0) equals (β−Φ(0))/ψ(β). Then at each positive x the ordinary derivative of W exists and equals Φ(0)W(x)+G(x).
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_9f.hex_40.Thm_AvramDividend_Classical_positive_laplace_interval_primitive_real
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq

set_option autoImplicit false
open MeasureTheory Filter Set Topology
open scoped Interval
open Kyprianou.Ch08

/-- Recover the zero-scale derivative from any nonnegative continuous density
with Laplace transform `(β - Φ(0)) / ψ(β)`. This uses no differentiability of
the original scale function and avoids integration by parts at infinity. -/

theorem Kyprianou.Ch08.StageB.source_scale_derivative_of_laplace_density (ψ W G : ℝ → ℝ) (hW : IsQScale ψ 0 W)
    (hGcont : ContinuousOn G (Ici 0))
    (hGnonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ G x)
    (hG : ∀ β : ℝ, Phi ψ 0 < β →
      IntegrableOn (fun y : ℝ => Real.exp (-β * y) * G y) (Ioi 0) ∧
      (∫ y in Ioi (0 : ℝ), Real.exp (-β * y) * G y ∂volume) =
        (β - Phi ψ 0) / ψ β) :
    ∀ x : ℝ, 0 < x →
      HasDerivAt W (Phi ψ 0 * W x + G x) x := by sorry

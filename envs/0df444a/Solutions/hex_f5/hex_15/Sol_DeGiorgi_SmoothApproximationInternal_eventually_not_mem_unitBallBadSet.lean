-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.eventually_not_mem_unitBallBadSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:29:22.200512+00:00
-- url     : https://prove2.me/submissions/fb31ccd9-1f1e-43df-8952-33eae3a8aad0

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_2b.hex_48.Thm_DeGiorgi_SmoothApproximationInternal_tendsto_unitBallApproxEps

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
omit [NeZero d]
namespace DeGiorgi.SmoothApproximationInternal
theorem _root_.solution {x : E}
    (hx1 : ‖x‖ ≠ 1) (hx2 : ‖x‖ ≠ 2) :
    ∀ᶠ n in atTop, x ∉ unitBallBadSet (d := d) (unitBallApproxEps n) := by
  by_cases hlt1 : ‖x‖ < 1
  · have hgap : 0 < 1 - ‖x‖ := by linarith
    have hev : ∀ᶠ n in atTop, unitBallApproxEps n < 1 - ‖x‖ :=
      tendsto_unitBallApproxEps (Iio_mem_nhds hgap)
    filter_upwards [hev] with n hn
    intro hxbad
    rcases hxbad with hxbad | hxbad
    · linarith [hxbad.1]
    · linarith [hxbad.1]
  · have hge1 : 1 ≤ ‖x‖ := by linarith
    by_cases hlt2 : ‖x‖ < 2
    · have hgt1 : 1 < ‖x‖ := by
        have hne1 : 1 ≠ ‖x‖ := by
          intro hEq
          exact hx1 (by simpa [Metric.mem_sphere, dist_zero_right, eq_comm] using hEq)
        exact lt_of_le_of_ne hge1 hne1
      let δ : ℝ := min (‖x‖ - 1) (2 - ‖x‖)
      have hδ : 0 < δ := by
        dsimp [δ]
        exact lt_min (sub_pos.mpr hgt1) (sub_pos.mpr hlt2)
      have hev : ∀ᶠ n in atTop, unitBallApproxEps n < δ :=
        tendsto_unitBallApproxEps (Iio_mem_nhds hδ)
      filter_upwards [hev] with n hn
      intro hxbad
      rcases hxbad with hxbad | hxbad
      · dsimp [δ] at hn
        have h1 : unitBallApproxEps n < ‖x‖ - 1 := lt_of_lt_of_le hn (min_le_left _ _)
        have h2 : unitBallApproxEps n < 2 - ‖x‖ := lt_of_lt_of_le hn (min_le_right _ _)
        linarith [hxbad.1, hxbad.2, h1, h2]
      · dsimp [δ] at hn
        have h2 : unitBallApproxEps n < 2 - ‖x‖ := lt_of_lt_of_le hn (min_le_right _ _)
        linarith [hxbad.1, h2]
    · have hge2 : 2 ≤ ‖x‖ := by linarith
      have hgt2 : 2 < ‖x‖ := by
        have hne2 : 2 ≠ ‖x‖ := by
          intro hEq
          exact hx2 (by simpa [Metric.mem_sphere, dist_zero_right, eq_comm] using hEq)
        exact lt_of_le_of_ne hge2 hne2
      have hgap : 0 < ‖x‖ - 2 := by linarith
      have hev : ∀ᶠ n in atTop, unitBallApproxEps n < ‖x‖ - 2 :=
        tendsto_unitBallApproxEps (Iio_mem_nhds hgap)
      filter_upwards [hev] with n hn
      intro hxbad
      rcases hxbad with hxbad | hxbad
      · linarith [hxbad.2, hn]
      · linarith [hxbad.2, hn]
end DeGiorgi.SmoothApproximationInternal

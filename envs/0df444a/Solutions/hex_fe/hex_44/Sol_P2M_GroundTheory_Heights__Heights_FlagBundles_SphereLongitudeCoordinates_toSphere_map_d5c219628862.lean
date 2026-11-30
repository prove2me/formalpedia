-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_toSphere_map_d5c219628862
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:07:40.357128+00:00
-- url     : https://prove2.me/submissions/002979e3-8e8c-4785-b8fe-81b759bbddb6

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_aa.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSphereLongitude
import Definitions.hex_03.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PSphereLongitudeCoordinates
import Theorems.hex_64.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_continuous_spherePoint_a04668be851a
import Theorems.hex_69.hex_05.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_toSphere_preimage_e3537185ae7c
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory Set
open scoped ENNReal Pointwise
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
namespace SphereLongitudeCoordinates
theorem _root_.solution :
    ((volume : Measure E3).toSphere).map (fun n : Sphere2 => (n : E3)) =
      (volume.restrict (Icc (-1 : ℝ) 1 ×ˢ Ioc 0 (2 * Real.pi))).map
        (fun p : ℝ × ℝ => spherePoint p.1 p.2) := by
  have hc := SphereLongitudeCoordinates.continuous_spherePoint
  ext s hs
  rw [Measure.map_apply measurable_subtype_coe hs,
    SphereLongitudeCoordinates.toSphere_preimage hs, ← lintegral_indicator_one hs,
    lintegral_map (measurable_one.indicator hs) hc.measurable, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  have hm : Measurable fun p : ℝ × ℝ => s.indicator (1 : E3 → ℝ≥0∞) (spherePoint p.1 p.2) :=
    (measurable_one.indicator hs).comp hc.measurable
  rw [lintegral_prod _ hm.aemeasurable]
  exact (lintegral_lintegral_swap (f := fun c φ => s.indicator (1 : E3 → ℝ≥0∞) (spherePoint c φ))
    hm.aemeasurable).symm
end SphereLongitudeCoordinates
end GroundTheory.Heights₂.Heights.FlagBundles

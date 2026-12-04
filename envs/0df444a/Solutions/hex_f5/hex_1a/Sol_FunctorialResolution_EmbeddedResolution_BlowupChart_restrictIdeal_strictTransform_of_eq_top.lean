-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.BlowupChart.restrictIdeal_strictTransform_of_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:46:58.465551+00:00
-- url     : https://prove2.me/submissions/a1619a84-49c3-4624-af6f-444ddc3190d7

import Mathlib
import Definitions.hex_f8.hex_36.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_Saturation
import Definitions.hex_be.hex_8d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransform
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_ec.hex_c3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChart
import Definitions.hex_13.hex_25.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChartComputations
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
import Definitions.hex_d2.hex_26.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateDivisorSmoothness
import Definitions.hex_2f.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ChartRing
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_95.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateDivisorBlowup
import Theorems.hex_39.hex_5b.Thm_FunctorialResolution_Blowup_comap_le_strictTransform
import Theorems.hex_dd.hex_44.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictIdeal_comap_top
import Theorems.hex_ed.hex_20.Thm_FunctorialResolution_EmbeddedResolution_comap_le_strictTransform
import Theorems.hex_c6.hex_e7.Thm_P2M_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_comap___a4ce28546e44


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.BlowupChart
variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : EtaleChart p U m} {S : Finset (Fin m)} {s : Fin m}
namespace FunctorialResolution.EmbeddedResolution.BlowupChart
theorem _root_.solution (B : BlowupChart π c S s)
    (Z D : X.IdealSheafData) (hD : restrictIdeal D U = ⊤) :
    restrictIdeal (Blowup.strictTransform π Z D) B.domain = ⊤ := by
  have h1 : restrictIdeal (D.comap π) B.domain = ⊤ := B.restrictIdeal_comap_top D hD
  have h2 : D.comap π ≤ Blowup.strictTransform π Z D := comap_le_strictTransform π Z D
  have h3 : restrictIdeal (D.comap π) B.domain ≤
      restrictIdeal (Blowup.strictTransform π Z D) B.domain := by
    rw [restrictIdeal_eq_comap_ι, restrictIdeal_eq_comap_ι]
    exact Scheme.IdealSheafData.comap_mono (Scheme.Opens.ι B.domain) h2
  rw [h1] at h3
  exact le_antisymm le_top h3
end FunctorialResolution.EmbeddedResolution.BlowupChart

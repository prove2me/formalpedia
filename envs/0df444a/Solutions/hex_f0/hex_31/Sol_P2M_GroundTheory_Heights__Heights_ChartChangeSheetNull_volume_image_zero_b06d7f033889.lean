-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_volume_image_zero_b06d7f033889
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:54.878616+00:00
-- url     : https://prove2.me/submissions/56e90239-8fc6-4c21-b88f-b0cbfe22c81a

import Mathlib
import Definitions.hex_4d.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartChangeSheetNull
import Definitions.hex_14.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetOnlyNull
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_f2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBadSetSmaller
import Definitions.hex_dc.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PChartChangeSheetNull
import Theorems.hex_8b.hex_42.Thm_P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_exists_poly_of_linForm_25e244713cce
import Theorems.hex_2d.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_DiscriminantSheetCover_volume_zero_set_7d2e5139c24e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
noncomputable section
open GroundTheory.Heights₂.Heights.ChartChangeSheetNull
variable {n d : ℕ}
namespace GroundTheory.Heights₂.Heights.ChartChangeSheetNull
theorem _root_.solution {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin d) (Fin n) ℂ}
    {u : Fin n → ℂ} (hJ : J.IsPrime) (hA : IsFiniteProjection J A) (hu : linForm u ∉ J) :
    volume ((fun x => A *ᵥ x) '' {x | x ∈ zeroSet J ∧ linEval u x = 0}) = 0 := by
  obtain ⟨c, hc, hcz⟩ := exists_poly_of_linForm hJ hA hu
  refine measure_mono_null ?_ (DiscriminantSheetCover.volume_zero_set c hc)
  rintro _ ⟨x, ⟨hx, hux⟩, rfl⟩
  exact hcz x hx hux
end GroundTheory.Heights₂.Heights.ChartChangeSheetNull

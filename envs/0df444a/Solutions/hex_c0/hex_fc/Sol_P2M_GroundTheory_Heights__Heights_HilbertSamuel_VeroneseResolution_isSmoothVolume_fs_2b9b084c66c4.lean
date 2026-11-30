-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseResolution_isSmoothVolume_fs_2b9b084c66c4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:37:24.736467+00:00
-- url     : https://prove2.me/submissions/fd453a2b-f823-4f5c-8708-a9b3ba20059a

import Mathlib
import Definitions.hex_5d.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
import Definitions.hex_a4.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanProjectiveVolume
import Definitions.hex_38.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseResolution
import Theorems.hex_5a.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_CP_fsVolumeDensity_pos_bae97233dfca


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Set
  GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.CP
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseResolution
variable {D : ℕ}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseResolution
theorem _root_.solution (D : ℕ) : IsSmoothVolume (projAtlas D) (fsMeasure D) := by
  refine ⟨inferInstance, fun j => ⟨fsVolumeDensity j, (fsVolume D).smooth j,
    fun y _ => fsVolumeDensity_pos j y, fun S hS hsub => ?_⟩⟩
  have hsub' : S ⊆ chartDomain (N := D) j := hsub
  change fsMeasure D S = ∫⁻ y in univ ∩ chartInv j ⁻¹' S, ENNReal.ofReal (fsVolumeDensity j y)
  rw [univ_inter]
  have h := ProjFS.setLIntegral_fsMeasure_chartDomain (N := D) j (S.indicator 1) (measurable_one.indicator hS)
  rw [lintegral_indicator_one hS, Measure.restrict_apply hS, inter_eq_left.mpr hsub'] at h
  rw [h, ← lintegral_indicator ((measurable_chartInv j) hS)]
  congr 1
  funext y
  by_cases hy : chartInv j y ∈ S
  · have hy' : y ∈ chartInv j ⁻¹' S := hy
    rw [indicator_of_mem hy, indicator_of_mem hy', Pi.one_apply, one_mul]
  · have hy' : y ∉ chartInv j ⁻¹' S := hy
    rw [indicator_of_notMem hy, indicator_of_notMem hy', zero_mul]
end GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseResolution

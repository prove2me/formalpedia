-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ForSecondHalf_PtsIntegrable_of_resExists_0c0b15db79e9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:57:49.344675+00:00
-- url     : https://prove2.me/submissions/afd40224-31b5-4694-a49b-f4502a52a081

import Mathlib
import Definitions.hex_d1.hex_8b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterHironaka
import Definitions.hex_d7.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_PtsIntegrable
import Theorems.hex_a6.hex_15.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_pushForward_integrable_c2e980dfe282
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_ce.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_Geo_brBad_null
import Theorems.hex_6d.hex_27.Thm_ReciprocityTheory_ChartRestriction_G_Geo_brFib_finite
import Theorems.hex_4f.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_Geo_brFibreSum_ae
import Theorems.hex_1b.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_Geo_brGood
import Theorems.hex_3f.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_brIntegrable
import Theorems.hex_8f.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_exists_anLogRes
import Theorems.hex_43.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_potOf_isPotential


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo
namespace GroundTheory.Heights₂.Heights.ForSecondHalf
namespace PtsIntegrable
theorem _root_.solution (hE : ResExistsStatement) : PtsIntegrableStatement := by
  intro K _ ι _ P e Ψ L A s hP hΨ hL hA hs
  obtain ⟨J, ⟨R⟩⟩ := exists_anLogRes hE hP
  exact (pushForward_integrable R.A (fun j => potOf R (L j)) (fun j => potOf_isPotential R (L j) (hL j))
    (brQ R Ψ) (brBad R Ψ) (brBad_null R Ψ hP hΨ) (brGood R Ψ) (brFib_finite R Ψ hP hΨ) _
    (brIntegrable R L A s hP hL hA hs)).congr ((brFibreSum_ae R Ψ L A s hP hΨ hL hA hs).mono fun y hy => hy.symm)
end PtsIntegrable
end GroundTheory.Heights₂.Heights.ForSecondHalf

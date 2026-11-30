-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_mInt_perm_56f302fe2d48
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:26:44.152986+00:00
-- url     : https://prove2.me/submissions/6a8ff9da-b8c6-40d0-a859-e8edcb9e8bdd

import Mathlib
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_de.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PWeightCocycle
import Theorems.hex_8d.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_tupleOfList_perm_bfd4124950ea
import Theorems.hex_02.hex_61.Thm_ReciprocityTheory_AnForm_M_mIntSymm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Finset
open ReciprocityTheory.AnForm.M
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
variable {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
theorem _root_.solution {n : ℕ} (A : FinHolAtlas n X) {L L' : List (LocPot X)} (h : L.Perm L')
    (hn : L.length = n) (g : X → ℝ) :
    mInt A (tupleOfList n L') g = mInt A (tupleOfList n L) g := by
  obtain ⟨σ, hσ⟩ := tupleOfList_perm h n hn
  rw [hσ]
  exact mIntSymm A _ σ g
end GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle

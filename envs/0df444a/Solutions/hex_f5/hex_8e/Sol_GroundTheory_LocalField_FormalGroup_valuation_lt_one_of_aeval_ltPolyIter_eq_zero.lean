-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.valuation_lt_one_of_aeval_ltPolyIter_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:27:39.00553+00:00
-- url     : https://prove2.me/submissions/b623056a-845b-4fef-81be-d450d749daf1

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Theorems.hex_fd.hex_14.Thm_GroundTheory_LocalField_FormalGroup_one_le_valuation_aeval_ltPolyIter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : Type*} [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]
variable {π : 𝒪[K]}
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution (hπ : Irreducible π) (n : ℕ) {z : L}
    (hz : aeval z ((ltPolyIter π n).map (algebraMap 𝒪[K] K)) = 0) : valuation L z < 1 := by
  by_contra h
  have := one_le_valuation_aeval_ltPolyIter hπ n (not_lt.mp h)
  rw [hz, map_zero] at this
  exact not_le.mpr zero_lt_one this
end GroundTheory.LocalField.FormalGroup

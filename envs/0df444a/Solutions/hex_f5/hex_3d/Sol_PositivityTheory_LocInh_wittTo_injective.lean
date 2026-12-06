-- Prove2me | solution 1 for PositivityTheory.LocInh.wittTo_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:59:36.178815+00:00
-- url     : https://prove2.me/submissions/c0db8cde-a7fb-450f-aeee-9dfe8c91f7b6

import Mathlib
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Theorems.hex_53.hex_92.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_exists_mem_ker_fontaineTheta_isUnit_coeff_one
import Theorems.hex_e7.hex_3a.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_isHausdorff_span_of_isUnit_coeff_one
import Theorems.hex_88.hex_97.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_ker_fontaineTheta_eq_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh
theorem _root_.solution : Function.Injective (wittToBDeRhamPlus ↥(normInteger ℂ_[l]) l) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  obtain ⟨ξ, hξ, h1⟩ := IsPerfectoidField.exists_mem_ker_fontaineTheta_isUnit_coeff_one ℂ_[l] l
  have hker := IsPerfectoidField.ker_fontaineTheta_eq_span hξ h1
  have hH := IsPerfectoidField.isHausdorff_span_of_isUnit_coeff_one hξ h1
  refine hH.haus w fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← hker, ACris.ker_eq_span_xiGen,
    Ideal.span_singleton_pow, ← ACris.algebraMap_dvd_iff, map_pow,
    ← toBDeRhamPlus_mem_span_pow_iff ACris.ker_eq_span_xiGen]
  have : toBDeRhamPlus ↥(normInteger ℂ_[l]) l (algebraMap _ _ w) = 0 := hw
  rw [this]
  exact Submodule.zero_mem _
end PositivityTheory.LocInh

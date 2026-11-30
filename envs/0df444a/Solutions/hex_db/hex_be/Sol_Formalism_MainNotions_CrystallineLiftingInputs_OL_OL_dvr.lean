-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.OL.OL_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:52:32.435612+00:00
-- url     : https://prove2.me/submissions/3ce84ee2-ee70-4d9d-b360-37840a53900e

import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
import Theorems.hex_06.hex_ab.Thm_Formalism_MainNotions_CrystallineLiftingInputs_OL_l_ne_zero
import Theorems.hex_da.hex_07.Thm_Formalism_MainNotions_CrystallineLiftingInputs_OL_l_mem_max
import Theorems.hex_78.hex_e9.Thm_Formalism_MainNotions_LiftingTheory_lkd_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.OL
open Formalism.BasicNotions Formalism.BasicNotions.Loc IsLocalRing
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.CrystallineLiftingInputs.OL
theorem _root_.solution (P : LocPrime l) (LL : FinExt l) : IsDiscreteValuationRing ↥(OL LL) := by
  letI := Formalism.MainNotions.LiftingTheory.lkd_local P LL
  have hfd : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  have hded : IsDedekindDomain ↥(OL LL) :=
    IsIntegralClosure.isDedekindDomain ℤ_[l] ℚ_[l] ↥LL.1 ↥(integralClosure ℤ_[l] ↥LL.1)
  have hnf : ¬ IsField ↥(OL LL) := fun hf => by
    have hm := l_mem_max P LL
    rw [isField_iff_maximalIdeal_eq.mp hf, Ideal.mem_bot] at hm
    exact l_ne_zero LL hm
  exact ((IsDiscreteValuationRing.TFAE _ hnf).out 0 2).mpr hded
end Formalism.MainNotions.CrystallineLiftingInputs.OL

-- Prove2me | solution 1 for GlobalTheory.T.unramifiedExtFrobenius_iterate_degree_eq_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T09:40:43.872245+00:00
-- url     : https://prove2.me/submissions/78a39779-6a7c-482b-9f6a-b05b0d2f93ce

import Mathlib
import Definitions.hex_e9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedExtFrobeniusIterateDegreeEqSelf
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_a9.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedExtFrobeniusIterateDegreeEqSelfStatement
import Theorems.hex_24.hex_da.Thm_GlobalTheory_LKLoc_frobR_iterate_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix GlobalTheory.LKLoc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)), FiniteDimensional ℚ_[p] K → ∀ (r : ℕ), 0 < r → ∀ x : Kn p K r, (⇑(frobR p K r))^[r] x = x := by
  first | exact @GlobalTheory.LKLoc.frobR_iterate_self | exact GlobalTheory.LKLoc.frobR_iterate_self | (intros; apply GlobalTheory.LKLoc.frobR_iterate_self <;> assumption)
end _root_.GlobalTheory.T

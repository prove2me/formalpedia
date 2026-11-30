-- Prove2me | solution 1 for GlobalTheory.LKRes.Model.inclQ_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:49:15.97531+00:00
-- url     : https://prove2.me/submissions/0e0d55f6-cb61-4546-90e8-37462f8d76db

import Mathlib
import Definitions.hex_5b.hex_cd.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CycFieldA
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKRes GlobalTheory.LKRes.Model
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
namespace GlobalTheory.LKRes.Model
theorem _root_.solution (r : ℕ) : Function.Injective (inclQ p K r) :=
  haveI : Nontrivial (KQ p K r) := by unfold KQ; infer_instance
  (inclQ p K r).toRingHom.injective
end GlobalTheory.LKRes.Model

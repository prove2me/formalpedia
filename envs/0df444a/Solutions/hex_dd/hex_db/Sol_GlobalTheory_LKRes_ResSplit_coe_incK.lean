-- Prove2me | solution 1 for GlobalTheory.LKRes.ResSplit.coe_incK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:20:28.2246+00:00
-- url     : https://prove2.me/submissions/c606c291-a7f3-47c4-a43c-49cdd9775600

import Mathlib
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_5b.hex_cd.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CycFieldA
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowRootOfUnity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct
open GlobalTheory GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
namespace GlobalTheory.LKRes.ResSplit
theorem _root_.solution (n : ℕ) (a : K) : ((incK p K n a : Kn p K n) : PadicAlgCl p) = a :=
  IntermediateField.coe_inclusion _ _
end GlobalTheory.LKRes.ResSplit

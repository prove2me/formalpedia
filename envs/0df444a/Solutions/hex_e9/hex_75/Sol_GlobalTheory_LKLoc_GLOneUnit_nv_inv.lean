-- Prove2me | solution 1 for GlobalTheory.LKLoc.GLOneUnit.nv_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:05:01.763508+00:00
-- url     : https://prove2.me/submissions/15c0013b-43bc-4d29-b8ba-572173cea228

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_59.hex_d4.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrExtC
import Definitions.hex_a4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NvEqOneOfIsCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix GlobalTheory.LKLoc
noncomputable section
open GlobalTheory GlobalTheory.LKLoc GlobalTheory.LKLoc.GLOneUnit
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ)
namespace GlobalTheory.LKLoc.GLOneUnit
theorem _root_.solution (g : GL (Fin 1) (Kn p K r)) : nv p K r g⁻¹ = (nv p K r g)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← map_mul, mul_inv_cancel, map_one])
end GlobalTheory.LKLoc.GLOneUnit

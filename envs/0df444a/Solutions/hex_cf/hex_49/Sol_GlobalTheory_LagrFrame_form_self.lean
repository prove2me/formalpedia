-- Prove2me | solution 1 for GlobalTheory.LagrFrame.form_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:19:06.965291+00:00
-- url     : https://prove2.me/submissions/a213c66d-552b-4c9b-86bf-e17b7629d6f7

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_68.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianCombinedIsotropic
import Theorems.hex_b9.hex_cf.Thm_GlobalTheory_LagrFrame_form_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix Topology
open GlobalTheory
open GlobalTheory.LagrFrame
variable {k : Type} [Field k] {κ : Type} [Fintype κ]
namespace GlobalTheory.LagrFrame
theorem _root_.solution (w : (κ → k) × (κ → k)) : form w w = 0 := by
  rw [form_apply]; ring
end GlobalTheory.LagrFrame

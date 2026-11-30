-- Prove2me | solution 1 for GlobalTheory.LagrFrame.finrank_space
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:08:30.302796+00:00
-- url     : https://prove2.me/submissions/438f1b8b-ec66-4017-833a-6981603f4ca4

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_68.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianCombinedIsotropic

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
theorem _root_.solution : Module.finrank k ((κ → k) × (κ → k)) = Fintype.card κ + Fintype.card κ := by
  simp [Module.finrank_prod, Module.finrank_fintype_fun_eq_card]
end GlobalTheory.LagrFrame

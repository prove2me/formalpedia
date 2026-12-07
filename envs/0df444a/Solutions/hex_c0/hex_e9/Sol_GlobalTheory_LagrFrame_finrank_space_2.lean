-- Prove2me | solution 2 for GlobalTheory.LagrFrame.finrank_space
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:34:23.852764+00:00
-- url     : https://prove2.me/submissions/2e0e11c7-d199-4aff-879d-1e43ac8f646a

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
theorem solution : Module.finrank k ((κ → k) × (κ → k)) = Fintype.card κ + Fintype.card κ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

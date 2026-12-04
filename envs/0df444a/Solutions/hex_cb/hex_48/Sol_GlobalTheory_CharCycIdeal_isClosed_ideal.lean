-- Prove2me | solution 1 for GlobalTheory.CharCycIdeal.isClosed_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:52:14.737506+00:00
-- url     : https://prove2.me/submissions/c7e344e4-bbbf-416c-b5ad-29c40ceea357

import Mathlib
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
import Definitions.hex_ae.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CycFacts
import Definitions.hex_21.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CycInertia
import Definitions.hex_f2.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_SpanCharacterSubCyclotomicEqOfPositiveWeight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
open GlobalTheory GlobalTheory.CharCycIdeal
namespace GlobalTheory.CharCycIdeal
theorem _root_.solution {l : ℕ} [Fact l.Prime] {B : Type} [CommRing B] [Algebra ℚ_[l] B] [TopologicalSpace B]
    [IsModuleTopology ℚ_[l] B] (J : Ideal B) : IsClosed (J : Set B) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨f, hf, hJ⟩ := Submodule.exists_le_ker_of_notMem (p := J.restrictScalars ℚ_[l]) (v := x) hx
  have hc : Continuous f := IsModuleTopology.continuous_of_linearMap f
  refine Filter.mem_of_superset ((isOpen_ne.preimage hc).mem_nhds (x := x) hf) fun y hy h => hy ?_
  exact hJ (x := y) h
end GlobalTheory.CharCycIdeal

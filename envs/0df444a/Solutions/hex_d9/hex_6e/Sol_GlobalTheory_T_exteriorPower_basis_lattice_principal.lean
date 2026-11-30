-- Prove2me | solution 1 for GlobalTheory.T.exteriorPower_basis_lattice_principal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:47:51.323396+00:00
-- url     : https://prove2.me/submissions/1bc91aeb-8dd0-42e9-bea6-b7cb4e1ce126

import Mathlib
import Definitions.hex_6e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorPowerBasisLatticePrincipal
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_24.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorPowerBasisLatticePrincipalStatement
import Theorems.hex_74.hex_de.Thm_GlobalTheory_span_wedge_of_span_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C : Type) [Field C] (O : Type) [CommRing O] [Algebra O C] (V : Type) [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V] (N : ℕ) (b : Module.Basis (Fin N) C V), Module.finrank C (⋀[C]^N V) = 1 ∧ exteriorPower.ιMulti C N b ≠ 0 ∧ Submodule.span O {w : ⋀[C]^N V | ∃ x : Fin N → V, (∀ i, x i ∈ (Submodule.span O (Set.range b) : Set V)) ∧ w = exteriorPower.ιMulti C N x} = Submodule.span O {exteriorPower.ιMulti C N b} := by
  first | exact @GlobalTheory.span_wedge_of_span_basis | exact GlobalTheory.span_wedge_of_span_basis | (intros; apply GlobalTheory.span_wedge_of_span_basis <;> assumption)
end _root_.GlobalTheory.T

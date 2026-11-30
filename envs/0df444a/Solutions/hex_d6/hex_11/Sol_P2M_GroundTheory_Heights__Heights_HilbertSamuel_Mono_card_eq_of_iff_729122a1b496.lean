-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_card_eq_of_iff_729122a1b496
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:26:24.826157+00:00
-- url     : https://prove2.me/submissions/0596130b-d0b4-401d-a9fe-819fe1262613

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e3.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLocalRep
import Definitions.hex_68.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantShift
import Definitions.hex_b5.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmAExpand
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_94.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfInjOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.Mono
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.Mono
theorem _root_.solution {La La' : AddSubgroup Ω} {Q Q' : Ω → Prop}
    (h : ∀ s, s ∈ La ∧ Q s ↔ s ∈ La' ∧ Q' s) :
    Nat.card {s : La // Q (s : Ω)} = Nat.card {s : La' // Q' (s : Ω)} :=
  Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ La) Q).trans
    ((Equiv.subtypeEquivRight h).trans (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ La') Q').symm))
end GroundTheory.Heights₂.Heights.HilbertSamuel.Mono

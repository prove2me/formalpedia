-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage2.sizes_from_representation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:06:52.478045+00:00
-- url     : https://prove2.me/submissions/99d87f0a-546c-451f-a801-4fabd04ae8b8

import Definitions.hex_57.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_PassageAtBaseSymmetricLevels
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage2
open Formalism.L2.Indef Formalism.L2.GlobalTheoryTheory.DivPassage
namespace Formalism.L2.GlobalTheoryTheory.DivPassage2
theorem _root_.solution : SizesFromRep := by
  intro K _ _ _ Γ _ _ D0 D1 B H0 H1 χ0 χ1 la hla
  refine ⟨Nat.card_pos, ?_, Nat.card_pos, ?_, hla⟩
  · show Nat.card H0 ≤ Fintype.card Γ
    rw [← Nat.card_eq_fintype_card]
    exact H0.card_le_card_group
  · show Nat.card H1 ≤ Fintype.card Γ
    rw [← Nat.card_eq_fintype_card]
    exact H1.card_le_card_group
end Formalism.L2.GlobalTheoryTheory.DivPassage2

-- Prove2me | Theorems.hex_0d.hex_1a.Thm_GlobalTheory_TateFree_eq_of_forall_pts
-- name    : GlobalTheory.TateFree.eq_of_forall_pts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T01:00:51.626923+00:00
-- url     : https://prove2.me/theorems/0d1a165c-7e35-4f2f-81a5-016f9736ffd3
-- title:
--   Tate Free: eq of forall pts
-- statement:
--   The Tate Free construction uses the eq of forall pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConvEqOneOfForallPairing.lean#L54-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConvEqOneOfForallPairing.lean#L54-L66

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_14.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsCounitEqOneMulEqZeroOfIsNilpotent
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv Module
open GlobalTheory
open GlobalTheory.TateFree
variable (O C A : Type) [CommRing O] [Field C] [Algebra O C] [IsIntegrallyClosedIn O C]
  [CommRing A]
variable [IsAlgClosed C] [CharZero C] [HopfAlgebra O A] [Module.Finite O A]
include C

theorem GlobalTheory.TateFree.eq_of_forall_pts [Module.Flat O A] {a b : A} (h : ∀ x : A →ₐ[O] O, x a = x b) :
    a = b := by sorry

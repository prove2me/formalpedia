-- Prove2me | Theorems.hex_31.hex_0d.Thm_Formalism_CyclotomicNorms_CycleTypeFiniteOrder_blocks_disjoint
-- name    : Formalism.CyclotomicNorms.CycleTypeFiniteOrder.blocks_disjoint
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T23:48:38.277733+00:00
-- url     : https://prove2.me/theorems/310d94a2-5d25-46f9-9fbd-5389c0b095e7
-- title:
--   Cycle Type Finite Order: blocks disjoint
-- statement:
--   The Cycle Type Finite Order construction uses the blocks disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CyclotomicNorms/NonsquarefreeBounds/IrreducibilityOfRestriction.lean#L300-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CyclotomicNorms/NonsquarefreeBounds/IrreducibilityOfRestriction.lean#L300-L309

import Definitions.hex_04.hex_0d.Def_Formalism_CyclotomicNorms_StatementT
import Definitions.hex_91.hex_d3.Def_Formalism_GaloisIrreducibility_NoSolvableTransitive
import Definitions.hex_04.hex_f2.Def_Lemmata_GeneralBFactSecondBis_Imports
import Definitions.hex_9f.hex_9a.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_IrreducibilityOfRestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open Formalism Formalism.CyclotomicNorms Formalism.CyclotomicNorms.CycleTypeFiniteOrder
variable {α K : Type*} [Fintype α] [DecidableEq α] [DecidableEq K] [Monoid K]
variable (σ : Equiv.Perm α) (L : α → K)
variable {σ L}

theorem Formalism.CyclotomicNorms.CycleTypeFiniteOrder.blocks_disjoint (hLi : Function.Injective L) {S T : Finset K} (hS : S ∈ blocks σ L)
    (hT : T ∈ blocks σ L) (hST : S ≠ T) : Disjoint S T := by sorry

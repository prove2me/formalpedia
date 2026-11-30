-- Prove2me | solution 1 for GlobalTheory.normal_of_commutator_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:24:04.471872+00:00
-- url     : https://prove2.me/submissions/ca2a5cfb-3c4b-4c08-81d2-cdcc599715c2

import Mathlib
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsQuadraticCharOfSplitTwoGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped commutatorElement Pointwise
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {G : Type} [Group G] (M : Subgroup G)
    (h : ⁅(⊤ : Subgroup G), ⊤⁆ ≤ M) : M.Normal := by
  constructor
  intro n hn g
  have h1 : ⁅g, n⁆ ∈ M :=
    h (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top n))
  have h2 := M.mul_mem h1 hn
  simpa [commutatorElement_def] using h2
end GlobalTheory

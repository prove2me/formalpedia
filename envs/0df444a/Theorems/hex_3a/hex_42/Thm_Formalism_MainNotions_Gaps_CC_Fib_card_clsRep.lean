-- Prove2me | Theorems.hex_3a.hex_42.Thm_Formalism_MainNotions_Gaps_CC_Fib_card_clsRep
-- name    : Formalism.MainNotions.Gaps.CC.Fib.card_clsRep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:07:11.462949+00:00
-- url     : https://prove2.me/theorems/3a42906a-8cd9-59a6-93a6-b2c0d3ebf1d1
-- title:
--   Fib: card cls Rep
-- statement:
--   The Fib construction uses the card cls Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountFib.lean#L277-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountFib.lean#L277-L286

import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_eb.hex_f5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountFib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Fib
open MulAction
variable {G : Type*} [Group G]

theorem Formalism.MainNotions.Gaps.CC.Fib.card_clsRep {Γ K U : Subgroup G} (hUK : U ≤ K) (rep : DoubleCoset.Quotient (Γ : Set G) K → G)
    (hrep : ∀ c, DoubleCoset.mk Γ K (rep c) = c) [Fintype (DoubleCoset.Quotient (Γ : Set G) K)]
    [Finite (K ⧸ U.subgroupOf K)] (hfin : ∀ c, Finite (Gam Γ K (rep c))) (htriv : ∀ x : G, Gam Γ U x = ⊥) :
    (Nat.card (DoubleCoset.Quotient (Γ : Set G) U) : ℝ) =
      ∑ c, (Nat.card (K ⧸ U.subgroupOf K) : ℝ) / Nat.card (Gam Γ K (rep c)) := by sorry

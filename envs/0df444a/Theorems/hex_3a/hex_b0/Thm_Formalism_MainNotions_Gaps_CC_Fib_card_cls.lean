-- Prove2me | Theorems.hex_3a.hex_b0.Thm_Formalism_MainNotions_Gaps_CC_Fib_card_cls
-- name    : Formalism.MainNotions.Gaps.CC.Fib.card_cls
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:14:18.730542+00:00
-- url     : https://prove2.me/theorems/3ab09303-fb79-5ea3-a7b5-4fcff6bd4197
-- title:
--   Fib: card cls
-- statement:
--   The Fib construction uses the card cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountFib.lean#L297-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountFib.lean#L297-L301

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

theorem Formalism.MainNotions.Gaps.CC.Fib.card_cls {Γ K U : Subgroup G} (hUK : U ≤ K) [Fintype (DoubleCoset.Quotient (Γ : Set G) K)]
    [Finite (K ⧸ U.subgroupOf K)] (hfin : ∀ g : G, Finite (Gam Γ K g)) (htriv : ∀ x : G, Gam Γ U x = ⊥) :
    (Nat.card (DoubleCoset.Quotient (Γ : Set G) U) : ℝ) =
      ∑ c : DoubleCoset.Quotient (Γ : Set G) K,
        (Nat.card (K ⧸ U.subgroupOf K) : ℝ) / Nat.card (Gam Γ K (Quotient.out c)) := by sorry

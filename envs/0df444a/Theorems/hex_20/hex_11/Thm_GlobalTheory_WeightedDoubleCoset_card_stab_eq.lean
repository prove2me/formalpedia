-- Prove2me | Theorems.hex_20.hex_11.Thm_GlobalTheory_WeightedDoubleCoset_card_stab_eq
-- name    : GlobalTheory.WeightedDoubleCoset.card_stab_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:22:13.075642+00:00
-- url     : https://prove2.me/theorems/2011396e-47d3-501b-a5a7-aaa153552c67
-- title:
--   Weighted Double Coset: card stab eq
-- statement:
--   The Weighted Double Coset construction uses the card stab eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SumInvCardStabEq.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SumInvCardStabEq.lean#L21-L23

import Mathlib
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_c3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumInvCardStabEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.WeightedDoubleCoset

theorem GlobalTheory.WeightedDoubleCoset.card_stab_eq {G : Type} [Group G] (Γ K : Subgroup G) (g : G) (γ₀ : Γ) (k : K) :
    Nat.card (Unfold.stab Γ K ((γ₀ : G) * g * k)) = Nat.card (Unfold.stab Γ K g) := by sorry

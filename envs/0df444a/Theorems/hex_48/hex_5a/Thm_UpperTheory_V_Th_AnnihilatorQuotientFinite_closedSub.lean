-- Prove2me | Theorems.hex_48.hex_5a.Thm_UpperTheory_V_Th_AnnihilatorQuotientFinite_closedSub
-- name    : UpperTheory.V.Th.AnnihilatorQuotientFinite.closedSub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:32:01.027083+00:00
-- url     : https://prove2.me/theorems/485a9384-f248-4b5d-be0b-5218e323da54
-- title:
--   Annihilator Quotient Finite: closed Sub
-- statement:
--   The Annihilator Quotient Finite construction uses the closed Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/HidaOrdinaryHecke/ClosedSub.lean#L5-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/HidaOrdinaryHecke/ClosedSub.lean#L5-L61

import Mathlib
import Definitions.hex_eb.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_HidaOrdinaryHecke_ClosedSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing

theorem UpperTheory.V.Th.AnnihilatorQuotientFinite.closedSub :
    ∀ {O T : Type} [CommRing O] [IsNoetherianRing O] [IsLocalRing O] [CommRing T] [IsLocalRing T] [Algebra O T] (I : Ideal T) [Module.Finite O (T ⧸ I)] (S : Subalgebra O T) (t : T), (∀ N : ℕ, ∃ s ∈ S, t - s ∈ maximalIdeal T ^ N) → ∃ s ∈ S, t - s ∈ I := by sorry

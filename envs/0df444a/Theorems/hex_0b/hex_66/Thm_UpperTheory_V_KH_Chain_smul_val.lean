-- Prove2me | Theorems.hex_0b.hex_66.Thm_UpperTheory_V_KH_Chain_smul_val
-- name    : UpperTheory.V.KH.Chain.smul_val
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:57:16.722768+00:00
-- url     : https://prove2.me/theorems/0b66d2d5-5f23-4dee-bb22-b2fc81c3804e
-- title:
--   Chain: smul val
-- statement:
--   The Chain construction uses the smul val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/FaceDSingle.lean#L97-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/FaceDSingle.lean#L97-L99

import Mathlib
import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory
open UpperTheory UpperTheory.V UpperTheory.V.KH

theorem UpperTheory.V.KH.Chain.smul_val {G P : Type} [Group G] [Preorder P] [MulAction G P]
    [CovariantClass G P (· • ·) (· < ·)] {p : ℕ} (g : G) (c : Chain P p) (j : Fin (p + 1)) :
    (g • c).1 j = g • c.1 j := by sorry

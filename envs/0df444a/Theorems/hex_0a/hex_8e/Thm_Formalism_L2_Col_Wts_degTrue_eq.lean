-- Prove2me | Theorems.hex_0a.hex_8e.Thm_Formalism_L2_Col_Wts_degTrue_eq
-- name    : Formalism.L2.Col.Wts.degTrue_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T05:31:25.401458+00:00
-- url     : https://prove2.me/theorems/0a8ece26-2353-57b1-931f-21b7bb4458df
-- title:
--   Wts: deg True eq
-- statement:
--   The Wts construction uses the deg True eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L589-L598
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L589-L598

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
open Formalism.L2.Col.Wts
variable {X : Fields} {Word : Type} {R : Ranks} (W : Wts X Word R)

theorem Formalism.L2.Col.Wts.degTrue_eq (u : Word) (τ : X.Tau) :
    W.degTrue u τ = W.deg u τ - (R.m : ℤ) * (((R.t + 1) / 2 : ℕ) : ℤ) := by sorry

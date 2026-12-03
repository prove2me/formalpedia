-- Prove2me | Theorems.hex_0f.hex_ed.Thm_Formalism_L2_Col_Wts_lamTrue_eq
-- name    : Formalism.L2.Col.Wts.lamTrue_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:31:04.573105+00:00
-- url     : https://prove2.me/theorems/0fed9371-547f-5f1b-89a0-40d0af270a55
-- title:
--   Wts: lam True eq
-- statement:
--   The Wts construction uses the lam True eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L484-L490
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L484-L490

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

theorem Formalism.L2.Col.Wts.lamTrue_eq (u : Word) (j : ℕ) (τ : X.Tau) (i : Fin (R.N j)) :
    ((W.lamTrue u j τ).w i : ℚ) = (W.lamN u j τ).w i - (j : ℚ) * (((R.t : ℚ) + 1) / 2) := by sorry

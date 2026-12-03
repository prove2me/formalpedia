-- Prove2me | Theorems.hex_1c.hex_0a.Thm_Formalism_L2_Col_Wts_lamV_eq
-- name    : Formalism.L2.Col.Wts.lamV_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T05:31:15.379594+00:00
-- url     : https://prove2.me/theorems/1c0a176f-7258-544a-967f-033719de65f0
-- title:
--   Wts: lam V eq
-- statement:
--   The Wts construction uses the lam V eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L562-L567
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L562-L567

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
variable {W}

theorem Formalism.L2.Col.Wts.lamV_eq (hW : W.Ok) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ R.m) (τ : X.Tau) (i : Fin R.nV) :
    ((W.lamV j τ).w i : ℚ) = (W.row τ).lamVQ j i := by sorry

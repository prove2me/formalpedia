-- Prove2me | Theorems.hex_34.hex_f4.Thm_Formalism_L2_Col_Wts_lamN_eq
-- name    : Formalism.L2.Col.Wts.lamN_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:30:57.099763+00:00
-- url     : https://prove2.me/theorems/34f4e14a-b3c5-5268-a950-805f413c8896
-- title:
--   Wts: lam N eq
-- statement:
--   The Wts construction uses the lam N eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L472-L482
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L472-L482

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

theorem Formalism.L2.Col.Wts.lamN_eq (u : Word) {j : ℕ} (hj : j ≤ R.m) (τ : X.Tau) (i : Fin (R.N j)) :
    ((W.lamN u j τ).w i : ℚ) =
      if h : i.1 < R.k then hcToWeightQ (W.hc u τ).u ⟨i.1, h⟩
      else -wG R ((W.hc u τ).e ⟨(i.1 - R.k) / (R.t + 1), R.blk_lt hj i h⟩) ((i.1 - R.k) / (R.t + 1) + 1) := by sorry

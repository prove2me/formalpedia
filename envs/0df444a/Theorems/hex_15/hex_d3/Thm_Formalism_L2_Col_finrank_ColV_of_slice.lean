-- Prove2me | Theorems.hex_15.hex_d3.Thm_Formalism_L2_Col_finrank_ColV_of_slice
-- name    : Formalism.L2.Col.finrank_ColV_of_slice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:18:34.830051+00:00
-- url     : https://prove2.me/theorems/15d3b510-0a7d-5a17-9a4d-b076c6fda902
-- title:
--   Col: finrank Col V of slice
-- statement:
--   The Col construction uses the finrank Col V of slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTRank.lean#L329-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTRank.lean#L329-L339

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.BasicNotions
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
open Classical

theorem Formalism.L2.Col.finrank_ColV_of_slice (hX : X.Ok) (u : Pr.Word) (j : ℕ)
    (σ : (colGSD W Ch u j).Slice (DiaG X.E (Pr.vT u))) :
    finrank X.K (ColV W Ch u j) = finrank X.K ((colGSD W Ch u j).restr σ.T).EqFun *
      ∏ P : {P // P ∈ Pr.vT u}, Nat.card (𝓞 X.E ⧸ P.1.asIdeal)ˣ := by sorry

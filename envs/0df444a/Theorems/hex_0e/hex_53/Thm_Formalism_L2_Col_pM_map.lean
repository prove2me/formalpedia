-- Prove2me | Theorems.hex_0e.hex_53.Thm_Formalism_L2_Col_pM_map
-- name    : Formalism.L2.Col.pM_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T17:37:47.12568+00:00
-- url     : https://prove2.me/theorems/0e537067-c4f9-44c4-95c3-f1eafc6a1234
-- title:
--   Col: p M map
-- statement:
--   The Col construction uses the p M map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZp.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZp.lean#L32-L35

import Mathlib
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Col
open Matrix
variable (R : Type) [CommRing R] {n : ℕ}

theorem Formalism.L2.Col.pM_map {S : Type} [CommRing S] (f : R →+* S) (s : Equiv.Perm (Fin n)) : (pM R s).map f = pM S s := by sorry

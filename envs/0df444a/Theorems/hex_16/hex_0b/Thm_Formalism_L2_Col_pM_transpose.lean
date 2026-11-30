-- Prove2me | Theorems.hex_16.hex_0b.Thm_Formalism_L2_Col_pM_transpose
-- name    : Formalism.L2.Col.pM_transpose
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T17:37:38.266896+00:00
-- url     : https://prove2.me/theorems/160bd9c6-df2f-48b2-8bfc-daf7cf8441d1
-- title:
--   Col: p M transpose
-- statement:
--   The Col construction uses the p M transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZp.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZp.lean#L25-L30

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

theorem Formalism.L2.Col.pM_transpose (s : Equiv.Perm (Fin n)) : (pM R s)ᵀ = pM R s⁻¹ := by sorry

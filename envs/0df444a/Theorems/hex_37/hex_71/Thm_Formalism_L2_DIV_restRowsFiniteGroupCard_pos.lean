-- Prove2me | Theorems.hex_37.hex_71.Thm_Formalism_L2_DIV_restRowsFiniteGroupCard_pos
-- name    : Formalism.L2.DIV.restRowsFiniteGroupCard_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:32:08.110802+00:00
-- url     : https://prove2.me/theorems/37712d44-71d8-5a8b-89ec-490d3ce001d9
-- title:
--   DIV: rest Rows Finite Group Card pos
-- statement:
--   The DIV construction uses the rest Rows Finite Group Card pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/TiedLemmas.lean#L286-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/TiedLemmas.lean#L286-L286

import Mathlib
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open TensorProduct Formalism.BasicNotions.Rows

theorem Formalism.L2.DIV.restRowsFiniteGroupCard_pos (D : Formalism.BasicNotions.D7) : 0 < D.what₂.restRowsFiniteGroupCard := by sorry

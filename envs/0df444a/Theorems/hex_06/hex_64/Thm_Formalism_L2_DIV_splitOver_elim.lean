-- Prove2me | Theorems.hex_06.hex_64.Thm_Formalism_L2_DIV_splitOver_elim
-- name    : Formalism.L2.DIV.splitOver_elim
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:26:29.236167+00:00
-- url     : https://prove2.me/theorems/0664a342-b682-53cf-be94-fbedd24bea7f
-- title:
--   DIV: split Over elim
-- statement:
--   The DIV construction uses the split Over elim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean#L54-L58

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.Col
variable {K V I I' : Type} [Field K] [AddCommGroup V] [Module K V] (a : I → Module.End K V)
  (b : I' → Module.End K V)

theorem Formalism.L2.DIV.splitOver_elim (ha : SplitOver a) (hb : SplitOver b) : SplitOver (Sum.elim a b) := by sorry

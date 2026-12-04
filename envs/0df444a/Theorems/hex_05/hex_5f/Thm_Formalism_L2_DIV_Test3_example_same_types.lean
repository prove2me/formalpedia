-- Prove2me | Theorems.hex_05.hex_5f.Thm_Formalism_L2_DIV_Test3_example_same_types
-- name    : Formalism.L2.DIV.Test3.example_same_types
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:26:18.652613+00:00
-- url     : https://prove2.me/theorems/055f6e4d-2009-5b86-a5b6-5c78edc62435
-- title:
--   Test3: example same types
-- statement:
--   The Test3 construction uses the example same types property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean#L528-L535
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean#L528-L535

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
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Test3
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Col Formalism.L2.NCov Formalism.L2.DIV Formalism.L2.DIV.Test

theorem Formalism.L2.DIV.Test3.example_same_types (P : Subgroup G3) : exampleRationalFamily.SameTypes3 P 1 tZs3 := by sorry

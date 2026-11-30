-- Prove2me | Theorems.hex_43.hex_0d.Thm_PositivityTheory_UnitarySelfGeneration_free_rank
-- name    : PositivityTheory.UnitarySelfGeneration.free_rank
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:43:04.519397+00:00
-- url     : https://prove2.me/theorems/430d2bad-c263-5db9-b3c1-884a5e7da8d7
-- title:
--   Unitary Self Generation: free rank
-- statement:
--   The Unitary Self Generation construction uses the free rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwGFree.lean#L21-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwGFree.lean#L21-L37

import Mathlib
import Definitions.hex_8c.hex_4b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration
attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem PositivityTheory.UnitarySelfGeneration.free_rank (B K L : Type) [CommRing B] [IsDomain B] [Field K] [Algebra B K] [AddCommGroup L] [Module B L]
    [Module.Finite B L] [Module.Projective B L] : Module.finrank K (K ⊗[B] L) = Module.finrank B L := by sorry

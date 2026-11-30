-- Prove2me | Theorems.hex_02.hex_a4.Thm_UpperTheory_V_AlgebraTools_subst_mul
-- name    : UpperTheory.V.AlgebraTools.subst_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:28:10.155057+00:00
-- url     : https://prove2.me/theorems/02a45b0a-8c6a-5c83-8ca2-92eb8bad2422
-- title:
--   Algebra Tools: subst mul
-- statement:
--   The Algebra Tools construction uses the subst mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/InducedAutomorphicForms/IsIrreducibleIff.lean#L68-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/InducedAutomorphicForms/IsIrreducibleIff.lean#L68-L73

import Mathlib
import Definitions.hex_43.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_InducedAutomorphicForms_IsIrreducibleIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.subst_mul {k n : Type} [CommRing k] [Fintype n] (A B : Matrix n n k) :
    subst (A * B) = (subst A).comp (subst B) := by sorry

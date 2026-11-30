-- Prove2me | Theorems.hex_26.hex_d1.Thm_UpperTheory_V_Pa_Det_sqExt
-- name    : UpperTheory.V.Pa.Det.sqExt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:07:00.132133+00:00
-- url     : https://prove2.me/theorems/26d1a5ce-917f-4081-ba52-61c09ac0dba4
-- title:
--   Det: sq Ext
-- statement:
--   The Det construction uses the sq Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/DeterminantPadicFree/FiniteOfGeneratedByOneElement.lean#L6-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/DeterminantPadicFree/FiniteOfGeneratedByOneElement.lean#L6-L34

import Definitions.hex_76.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_FrameWith
import Mathlib.RingTheory.PowerSeries.Expand
import Definitions.hex_f9.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_FiniteOfGeneratedByOneElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa

theorem UpperTheory.V.Pa.Det.sqExt :
    ∀ {K : Type} [Field K], ∃ j : PowerSeries K →+* PowerSeries K, Function.Injective j ∧ IsLocalHom j ∧ j.Finite ∧ j PowerSeries.X = PowerSeries.X ^ 2 := by sorry

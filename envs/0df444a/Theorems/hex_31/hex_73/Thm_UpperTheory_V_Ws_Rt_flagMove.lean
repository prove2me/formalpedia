-- Prove2me | Theorems.hex_31.hex_73.Thm_UpperTheory_V_Ws_Rt_flagMove
-- name    : UpperTheory.V.Ws.Rt.flagMove
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:24:52.97477+00:00
-- url     : https://prove2.me/theorems/3173643a-ef76-5036-a8e9-951e787017b0
-- title:
--   Rt: flag Move
-- statement:
--   The Rt construction uses the flag Move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/GradedFlagMoves/FlagMove.lean#L26-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/GradedFlagMoves/FlagMove.lean#L26-L47

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_93.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_GradedFlagMoves_FlagMove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.Rt.flagMove :
    ∀ (k : Type) [Field k] (X X' Z n n' : M4 k), X * X' = 1 → IsLow n → IsLow n' → IsUp (adj n' * X * n) → IsUp (adj n * Z * n) →
      IsUp (adj n' * (X * Z * X') * n') ∧ ∀ i, (adj n' * (X * Z * X') * n') i i = (adj n * Z * n) i i := by sorry

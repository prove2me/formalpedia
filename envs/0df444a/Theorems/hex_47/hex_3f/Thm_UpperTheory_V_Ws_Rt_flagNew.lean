-- Prove2me | Theorems.hex_47.hex_3f.Thm_UpperTheory_V_Ws_Rt_flagNew
-- name    : UpperTheory.V.Ws.Rt.flagNew
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:20:50.805824+00:00
-- url     : https://prove2.me/theorems/473f15dd-c723-5aa6-9bb0-420acca92c16
-- title:
--   Rt: flag New
-- statement:
--   The Rt construction uses the flag New property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/GradedFlagMoves/FlagNew.lean#L80-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/GradedFlagMoves/FlagNew.lean#L80-L139

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_96.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_GradedFlagMoves_FlagNew
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.Rt.flagNew :
    ∀ (k : Type) [Field k] (ν : k) (X n : M4 k), ν ≠ 0 → IsGSp ν X → IsLow n → ((SuppM nP X ∧ SuppM qQ n) ∨ SuppM nM X) →
      ∃ n' : M4 k, IsLow n' ∧ IsUp (adj n' * X * n) ∧ (SuppM nP X ∧ SuppM qQ n → SuppM qQ n') := by sorry

-- Prove2me | Theorems.hex_36.hex_d2.Thm_UpperTheory_V_Ws_Rq_conjFlag
-- name    : UpperTheory.V.Ws.Rq.conjFlag
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:21:33.158198+00:00
-- url     : https://prove2.me/theorems/36d25386-2647-5201-993c-fb33aeca8f0c
-- title:
--   Rq: conj Flag
-- statement:
--   The Rq construction uses the conj Flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RootsOfUnityShapes/ConjFlag.lean#L36-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RootsOfUnityShapes/ConjFlag.lean#L36-L84

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_3d.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RootsOfUnityShapes_ConjFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.Rq.conjFlag :
    ∀ (R : Type) [CommRing R] (ν : R) (X Y Z n₀ n : M4 R), IsUnit ν → IsGSp ν X → IsLow n₀ → IsLow n → IsUp (adj n * X * n₀) →
      Z * X = X * Y → IsUp (adj n₀ * Y * n₀) → IsUp (adj n * Z * n) ∧ ∀ i, (adj n * Z * n) i i = (adj n₀ * Y * n₀) i i := by sorry

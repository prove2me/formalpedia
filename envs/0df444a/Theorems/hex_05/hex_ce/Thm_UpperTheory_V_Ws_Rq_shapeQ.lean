-- Prove2me | Theorems.hex_05.hex_ce.Thm_UpperTheory_V_Ws_Rq_shapeQ
-- name    : UpperTheory.V.Ws.Rq.shapeQ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:45:32.963755+00:00
-- url     : https://prove2.me/theorems/05ceee1d-0802-5cbc-849d-bf83fd97e453
-- title:
--   Rq: shape Q
-- statement:
--   The Rq construction uses the shape Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RootsOfUnityShapes/ShapeQ.lean#L6-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RootsOfUnityShapes/ShapeQ.lean#L6-L59

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_3c.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RootsOfUnityShapes_ShapeQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.Rq.shapeQ :
    ∀ (R : Type) [CommRing R] (X n₀ : M4 R), SuppM nP X → (∀ i, IsUnit (X i i)) → IsLow n₀ → SuppM qQ n₀ →
      (IsUnit ((X * n₀) 0 0) ∧ IsUnit ((X * n₀) 0 0 * (X * n₀) 1 1 - (X * n₀) 0 1 * (X * n₀) 1 0)) ∧
        ∀ n : M4 R, IsLow n → IsUp (adj n * X * n₀) → SuppM qQ n := by sorry

-- Prove2me | Theorems.hex_31.hex_19.Thm_GroundTheory_Global_reduceHom_val
-- name    : GroundTheory.Global.reduceHom_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:58:23.545199+00:00
-- url     : https://prove2.me/theorems/3119b454-3344-5964-af4a-b92777332438
-- title:
--   Global: reduce Hom val
-- statement:
--   The Global construction uses the reduce Hom val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionIsogeny.lean#L170-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionIsogeny.lean#L170-L172

import Mathlib
import Definitions.hex_ff.hex_a9.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionRespectsAdd
import Definitions.hex_b0.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionIsogeny
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped Polynomial.Bivariate
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
  [DecidableEq (ResidueField (gaussRing (gaussCurve W W)))]
variable [W.IsElliptic]
variable (W' : WeierstrassCurve 𝒪) [W'.IsElliptic]

theorem GroundTheory.Global.reduceHom_val (Q : isogHom (W.baseChange K) (W'.baseChange K)) :
    (reduceHom K W W' Q).1 = reduceFF K W W' Q.1 := by sorry

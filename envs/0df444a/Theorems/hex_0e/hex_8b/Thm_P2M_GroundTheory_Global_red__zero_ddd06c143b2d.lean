-- Prove2me | Theorems.hex_0e.hex_8b.Thm_P2M_GroundTheory_Global_red__zero_ddd06c143b2d
-- name    : P2M_GroundTheory_Global_red__zero_ddd06c143b2d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:52:46.145076+00:00
-- url     : https://prove2.me/theorems/0e8bc968-172e-5cd3-bae2-15777441b34c
-- title:
--   P2 M Ground Theory Global red  zero ddd06c143b2d: P2 M Ground Theory Global red  zero ddd06c143b2d
-- statement:
--   The P2 M Ground Theory Global red  zero ddd06c143b2d construction uses the P2 M Ground Theory Global red  zero ddd06c143b2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionNonconstant.lean#L86-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionNonconstant.lean#L86-L87

import Mathlib
import Definitions.hex_cd.hex_e5.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionComp
import Definitions.hex_4a.hex_bb.Def_GroundTheory_GlobalFields_ComplexMultiplication_RespectsAddGeneric
import Definitions.hex_5e.hex_62.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescent
import Definitions.hex_1d.hex_2a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionNonconstant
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
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W W' : WeierstrassCurve 𝒪)
variable [DecidableEq (ResidueField (gaussRing (gaussCurve W W')))]

theorem P2M_GroundTheory_Global_red__zero_ddd06c143b2d (V : WeierstrassCurve 𝒪) : red₂ K W W' V 0 = 0 := by sorry

alias «GroundTheory».«Global».«red₂_zero» := P2M_GroundTheory_Global_red__zero_ddd06c143b2d

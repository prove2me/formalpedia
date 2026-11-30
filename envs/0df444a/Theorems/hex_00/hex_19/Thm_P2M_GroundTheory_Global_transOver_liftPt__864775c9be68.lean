-- Prove2me | Theorems.hex_00.hex_19.Thm_P2M_GroundTheory_Global_transOver_liftPt__864775c9be68
-- name    : P2M_GroundTheory_Global_transOver_liftPt__864775c9be68
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:51:27.505243+00:00
-- url     : https://prove2.me/theorems/001902e8-cfa1-50c4-9a99-9b837bcf4c36
-- title:
--   P2 M Ground Theory Global trans Over lift Pt  864775c9be68: P2 M Ground Theory Global trans Over lift Pt  864775c9be68
-- statement:
--   The P2 M Ground Theory Global trans Over lift Pt  864775c9be68 construction uses the P2 M Ground Theory Global trans Over lift Pt  864775c9be68 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionRespectsAdd.lean#L198-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionRespectsAdd.lean#L198-L201

import Mathlib
import Definitions.hex_08.hex_cc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionEval
import Definitions.hex_d2.hex_9d.Def_GroundTheory_GlobalFields_ComplexMultiplication_RespectsAddUniversal
import Definitions.hex_9d.hex_27.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChange
import Definitions.hex_ff.hex_a9.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionRespectsAdd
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
variable [DecidableEq (ResidueField (gaussRing (gaussCurve W W)))]
variable [W.IsElliptic]

theorem P2M_GroundTheory_Global_transOver_liftPt__864775c9be68 :
    TransOver (W.baseChange K) (W.baseChange K).toAffine.FunctionField (liftPt₂ K W) := by sorry

alias «GroundTheory».«Global».«transOver_liftPt₂» := P2M_GroundTheory_Global_transOver_liftPt__864775c9be68

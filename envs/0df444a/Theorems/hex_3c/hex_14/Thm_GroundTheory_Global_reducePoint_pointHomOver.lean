-- Prove2me | Theorems.hex_3c.hex_14.Thm_GroundTheory_Global_reducePoint_pointHomOver
-- name    : GroundTheory.Global.reducePoint_pointHomOver
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:11:15.625482+00:00
-- url     : https://prove2.me/theorems/3c14c0a6-3b7a-5436-98d3-68b60e8efa50
-- title:
--   Global: reduce Point point Hom Over
-- statement:
--   The Global construction uses the reduce Point point Hom Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionAtPoint.lean#L207-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionAtPoint.lean#L207-L214

import Mathlib
import Definitions.hex_bb.hex_00.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionIsogenyMap
import Definitions.hex_a4.hex_e8.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeField
import Definitions.hex_d2.hex_9d.Def_GroundTheory_GlobalFields_ComplexMultiplication_RespectsAddUniversal
import Definitions.hex_d8.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_TorsionReduction
import Definitions.hex_ac.hex_6e.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionAtPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
universe u
universe v w
variable {𝒪 : Type w} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type v) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] {W W' : WeierstrassCurve 𝒪}
  [W.IsElliptic] [W'.IsElliptic] [DecidableEq K] [DecidableEq (ResidueField 𝒪)]
  [PerfectField K] [PerfectField (ResidueField 𝒪)]
  (Ω : Type v) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [DecidableEq Ω]
  (Ωk : Type w) [Field Ωk] [Algebra (ResidueField 𝒪) Ωk] [IsAlgClosed Ωk] [DecidableEq Ωk]

theorem GroundTheory.Global.reducePoint_pointHomOver (φ : Isogeny (W.baseChange K) (W'.baseChange K))
    (R : (W.baseChange K).toAffine.Point) :
    reducePoint K W' (pointHomOver Ω φ R) =
      pointHomOver Ωk (reduceIsogeny K W W' φ) (reducePoint K W R) := by sorry

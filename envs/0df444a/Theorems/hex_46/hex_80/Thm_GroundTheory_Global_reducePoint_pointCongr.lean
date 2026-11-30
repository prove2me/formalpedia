-- Prove2me | Theorems.hex_46.hex_80.Thm_GroundTheory_Global_reducePoint_pointCongr
-- name    : GroundTheory.Global.reducePoint_pointCongr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:28:09.930222+00:00
-- url     : https://prove2.me/theorems/468054ec-ea26-5b1c-ac92-c7bb2d391b17
-- title:
--   Global: reduce Point point Congr
-- statement:
--   The Global construction uses the reduce Point point Congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionEval.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionEval.lean#L51-L56

import Mathlib
import Definitions.hex_14.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionMap
import Definitions.hex_ae.hex_11.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionLift
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_08.hex_cc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionEval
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

theorem GroundTheory.Global.reducePoint_pointCongr {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    (K : Type*) [Field K] [Algebra 𝒪 K] [DecidableEq K] [DecidableEq (ResidueField 𝒪)]
    {V₁ V₂ : WeierstrassCurve 𝒪} (h : V₁ = V₂) (P : (curveK K V₁).Point) :
    reducePoint K V₂ (pointCongr (congrArg (fun V => V.map (algebraMap 𝒪 K)) h) P) =
      pointCongr (congrArg (fun V => V.map (residue 𝒪)) h) (reducePoint K V₁ P) := by sorry

-- Prove2me | Theorems.hex_00.hex_86.Thm_P2M_GroundTheory_Global_isGenPt_liftPt___97c45c488d93
-- name    : P2M_GroundTheory_Global_isGenPt_liftPt___97c45c488d93
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:51:27.700164+00:00
-- url     : https://prove2.me/theorems/00866ea1-3440-50a2-ad40-10612a3bf1d4
-- title:
--   P2 M Ground Theory Global is Gen Pt lift Pt   97c45c488d93: P2 M Ground Theory Global is Gen Pt lift Pt   97c45c488d93
-- statement:
--   The P2 M Ground Theory Global is Gen Pt lift Pt   97c45c488d93 construction uses the P2 M Ground Theory Global is Gen Pt lift Pt   97c45c488d93 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionRespectsAdd.lean#L205-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionRespectsAdd.lean#L205-L206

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

theorem P2M_GroundTheory_Global_isGenPt_liftPt___97c45c488d93 : IsGenPt (W.baseChange K) (liftPt₁ K W + liftPt₂ K W) := by sorry

alias «GroundTheory».«Global».«isGenPt_liftPt₁₂» := P2M_GroundTheory_Global_isGenPt_liftPt___97c45c488d93

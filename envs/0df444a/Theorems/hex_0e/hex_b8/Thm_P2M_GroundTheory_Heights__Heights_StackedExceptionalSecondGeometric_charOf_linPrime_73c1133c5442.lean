-- Prove2me | Theorems.hex_0e.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_charOf_linPrime_73c1133c5442
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_charOf_linPrime_73c1133c5442
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:41:31.16513+00:00
-- url     : https://prove2.me/theorems/0eb8c5fe-1514-5c85-a780-ad07835ba7ba
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Second Geometric char Of lin Prime 73c1133c5442: P2 M Ground Theory Heights  Heights Stacked Exceptional Second Geometric char Of lin Prime 73c1
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Second Geometric char Of lin Prime 73c1133c5442 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Second Geometric char Of lin Prime 73c1133c5442 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoSecond.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoSecond.lean#L21-L30

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_b8.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalSecondGeometric
variable {T : Type} [Fintype T] {k : Type} [Field k]

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_charOf_linPrime_73c1133c5442 {n : ℕ} (α : T → k) (M : T → Fin n → k) : charOf (linPrime α M) = ringChar k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalSecondGeometric».«charOf_linPrime» := P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_charOf_linPrime_73c1133c5442

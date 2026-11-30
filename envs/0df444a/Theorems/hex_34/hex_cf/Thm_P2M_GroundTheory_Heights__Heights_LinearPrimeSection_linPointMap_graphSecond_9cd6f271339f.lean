-- Prove2me | Theorems.hex_34.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeSection_linPointMap_graphSecond_9cd6f271339f
-- name    : P2M_GroundTheory_Heights__Heights_LinearPrimeSection_linPointMap_graphSecond_9cd6f271339f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:03:07.321492+00:00
-- url     : https://prove2.me/theorems/34cffb2d-fe4e-54a8-8b6f-fdff018fca98
-- title:
--   P2 M Ground Theory Heights  Heights Linear Prime Section lin Point Map graph Second 9cd6f271339f: P2 M Ground Theory Heights  Heights Linear Prime Section lin Point Map graph Second 9cd6f271339f
-- statement:
--   The P2 M Ground Theory Heights  Heights Linear Prime Section lin Point Map graph Second 9cd6f271339f construction uses the P2 M Ground Theory Heights  Heights Linear Prime Section lin Point Map graph Second 9cd6f271339f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeCut.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeCut.lean#L18-L20

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_d1.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeCut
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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.LinearPrimeSection
variable {T : Type} [Fintype T] {k : Type} [Field k]

theorem P2M_GroundTheory_Heights__Heights_LinearPrimeSection_linPointMap_graphSecond_9cd6f271339f {m : ℕ} (α : T → k) (M : T → Fin m → k) (t : T) :
    linPointMap α M (graphSecond t) = ellForm M t := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LinearPrimeSection».«linPointMap_graphSecond» := P2M_GroundTheory_Heights__Heights_LinearPrimeSection_linPointMap_graphSecond_9cd6f271339f

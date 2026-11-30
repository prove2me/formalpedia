-- Prove2me | Theorems.hex_21.hex_07.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_fstEmb_linD_5e30934e65e2
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_fstEmb_linD_5e30934e65e2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:57:55.030811+00:00
-- url     : https://prove2.me/theorems/21075573-b622-5bb7-9f8f-6e754f63dfb2
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric fst Emb lin D 5e30934e65e2: P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric fst Emb lin D 5e30934e65e2
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric fst Emb lin D 5e30934e65e2 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional First Geometric fst Emb lin D 5e30934e65e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L177-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoFirst.lean#L177-L178

import Mathlib
import Definitions.hex_d2.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExc
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
  Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
variable {T : Type} [Fintype T] [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_fstEmb_linD_5e30934e65e2 (m : T → ℤ) : fstEmb (linD m) = ∑ s, C (m s) * graphFirst s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalFirstGeometric».«fstEmb_linD» := P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_fstEmb_linD_5e30934e65e2

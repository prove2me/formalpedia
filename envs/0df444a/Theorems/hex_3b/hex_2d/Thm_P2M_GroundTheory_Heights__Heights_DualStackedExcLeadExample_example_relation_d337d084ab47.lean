-- Prove2me | Theorems.hex_3b.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_DualStackedExcLeadExample_example_relation_d337d084ab47
-- name    : P2M_GroundTheory_Heights__Heights_DualStackedExcLeadExample_example_relation_d337d084ab47
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:30:29.404036+00:00
-- url     : https://prove2.me/theorems/3b2de846-f76e-512f-add9-3820ece8d343
-- title:
--   P2 M Ground Theory Heights  Heights Dual Stacked Exc Lead Example example relation d337d084ab47: P2 M Ground Theory Heights  Heights Dual Stacked Exc Lead Example example relation d337d084ab47
-- statement:
--   The P2 M Ground Theory Heights  Heights Dual Stacked Exc Lead Example example relation d337d084ab47 construction uses the P2 M Ground Theory Heights  Heights Dual Stacked Exc Lead Example example relation d337d084ab47 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/StatementsDualStackedExcLead.lean#L66-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/StatementsDualStackedExcLead.lean#L66-L73

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.DualStackedExcLeadExample

theorem P2M_GroundTheory_Heights__Heights_DualStackedExcLeadExample_example_relation_d337d084ab47 :
    stackedFormEval dualBasisStandard DualStackedExcResidueExample.halfBasis
      (graphSecond () - C 2 * graphFirst ()) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«DualStackedExcLeadExample».«example_relation» := P2M_GroundTheory_Heights__Heights_DualStackedExcLeadExample_example_relation_d337d084ab47

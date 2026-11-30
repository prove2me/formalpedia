-- Prove2me | Theorems.hex_23.hex_90.Thm_GlobalTheory_Diag_PG_standingHypotheses_of_glob0_nodes_Tr_bounds
-- name    : GlobalTheory.Diag.PG.standingHypotheses_of_glob0_nodes_Tr_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:51:04.542711+00:00
-- url     : https://prove2.me/theorems/239065cb-2155-5e90-8220-868d6110e64f
-- title:
--   PG: standing Hypotheses of glob0 nodes Tr bounds
-- statement:
--   The PG construction uses the standing Hypotheses of glob0 nodes Tr bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HypothesesOfGlobalRowsAndNodes.lean#L13-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HypothesesOfGlobalRowsAndNodes.lean#L13-L121

import Mathlib
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_b8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ToGlob0
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_c5.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalRankNumberBoundsRankClausesFirstHalfStatement
import Definitions.hex_85.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalRankNumberBoundsRootDiscriminantClausesStatement
import Definitions.hex_f1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalRankNumberBoundsSizeComparisonsStatement
import Definitions.hex_2f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalRankNumberBoundsGapsExceedStatement
import Definitions.hex_d2.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HypothesesOfGlobalRowsAndNodes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S GlobalTheory.Diag.PG
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG

theorem GlobalTheory.Diag.PG.standingHypotheses_of_glob0_nodes_Tr_bounds : ∀ eps CD : ℝ, 0 < eps → eps < 1 / 52 → 3 ≤ CD → ∀ C' Cl Cg : ℝ, 0 < Cl → Cl ≤ CD →
    ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (D : D7) (large₂ : SizeData₂ D) (cT CT : ℝ), large₂.sc.L = x ^ eps → 8 * large₂.CGam ≤ C' →
      Glob0 D x eps CD Cg → Nodes D x eps →
      (∀ u, large₂.sc.b ^ (cT * (D.R.m : ℝ)) ≤ Tr D u ∧ Tr D u ≤ large₂.sc.b ^ (CT * (D.R.m : ℝ))) →
      StandingHypotheses D large₂ C' Cl Cg (1 / 4) 3 cT CT := by sorry

-- Prove2me | Theorems.hex_45.hex_57.Thm_P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_RRv_pos__80a4c5b1c896
-- name    : P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_RRv_pos__80a4c5b1c896
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:03:05.63647+00:00
-- url     : https://prove2.me/theorems/455785f3-0e7c-57ac-a922-70fdcedefd88
-- title:
--   P2 M Formalism Main Notions Gaps Etale Weight Gaps RRv pos  80a4c5b1c896: P2 M Formalism Main Notions Gaps Etale Weight Gaps RRv pos  80a4c5b1c896
-- statement:
--   The P2 M Formalism Main Notions Gaps Etale Weight Gaps RRv pos  80a4c5b1c896 construction uses the P2 M Formalism Main Notions Gaps Etale Weight Gaps RRv pos  80a4c5b1c896 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ModulusPosOfThirdHypothesis.lean#L177-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ModulusPosOfThirdHypothesis.lean#L177-L183

import Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
import Definitions.hex_53.hex_40.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ModulusPosOfThirdHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}

theorem P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_RRv_pos__80a4c5b1c896 (D : D7) (CR : ℝ) : 0 < WeightFamilies.RRv D CR := by sorry

alias «Formalism».«MainNotions».«Gaps».«EtaleWeightGaps».«RRv_pos'» := P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_RRv_pos__80a4c5b1c896

-- Prove2me | Theorems.hex_30.hex_9e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_generators_le_restricted_span
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.generators_le_restricted_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:58:27.654477+00:00
-- url     : https://prove2.me/theorems/309e09d0-0a41-50f8-8092-e1e3fc01ec6f
-- title:
--   Etale Weight Gaps: generators le restricted span
-- statement:
--   The Etale Weight Gaps construction uses the generators le restricted span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/GeneratorsLeRestrictedSpan.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/GeneratorsLeRestrictedSpan.lean#L38-L39

import Definitions.hex_f4.hex_53.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ReductionUniformizerSmulMem
import Definitions.hex_a1.hex_e8.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_GeneratorsLeRestrictedSpan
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
variable {X : PJ D B P j} {wL wF : WeightFamilies.Wt D j} {T : ℕ} (G : GlobalFamilyData X (addL wF wL T) wL wF)
  (la : HeightOneSpectrum (𝓞 B.KO))

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.generators_le_restricted_span : N1 G la ≤ (NovK G la).restrictScalars (Op X la G.N) := by sorry

-- Prove2me | Theorems.hex_29.hex_43.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Kp_charZero
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Kp_charZero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:38:50.737157+00:00
-- url     : https://prove2.me/theorems/29438c37-2ba9-587c-bba2-7edad05c4b6a
-- title:
--   Etale Weight Gaps: Kp char Zero
-- statement:
--   The Etale Weight Gaps construction uses the Kp char Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/FinitePtsOfCurve.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/FinitePtsOfCurve.lean#L12-L14

import Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
import Definitions.hex_ec.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_EfRankSum
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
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
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Kp_charZero (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ) : CharZero (Kp X la N) := by sorry

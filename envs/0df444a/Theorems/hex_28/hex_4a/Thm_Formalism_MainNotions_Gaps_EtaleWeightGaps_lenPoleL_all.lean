-- Prove2me | Theorems.hex_28.hex_4a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_lenPoleL_all
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.lenPoleL_all
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:48:46.017059+00:00
-- url     : https://prove2.me/theorems/284aeeb0-2a8e-59a0-8400-79770eee564b
-- title:
--   Etale Weight Gaps: len Pole L all
-- statement:
--   The Etale Weight Gaps construction uses the len Pole L all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/TheoremZeroBundledOfLift.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/TheoremZeroBundledOfLift.lean#L13-L16

import Definitions.hex_df.hex_c0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LengthBaseT0
import Definitions.hex_bd.hex_88.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LengthPoleInLift
import Definitions.hex_a8.hex_60.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroBundledOfLengths
import Definitions.hex_e2.hex_a1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroBundledOfLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.lenPoleL_all {D : D7} {B : Formalism.MainNotions.WeightFamilies.Prov D} {P : Formalism.MainNotions.ModuliIntegralCharts.Prov D} :
    ∀ (j : ℕ) (X : PJ D B P j) (ka wL wF : Formalism.MainNotions.WeightFamilies.Wt D j), LenPoleL (X := X) (ka := ka) (wL := wL) (wF := wF) := by sorry

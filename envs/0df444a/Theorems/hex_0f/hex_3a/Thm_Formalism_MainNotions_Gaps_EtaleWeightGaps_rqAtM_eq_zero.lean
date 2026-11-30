-- Prove2me | Theorems.hex_0f.hex_3a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_rqAtM_eq_zero
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.rqAtM_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:09:14.221283+00:00
-- url     : https://prove2.me/theorems/0f3a7017-32c8-5ae2-be5c-dffccd852724
-- title:
--   Etale Weight Gaps: rq At M eq zero
-- statement:
--   The Etale Weight Gaps construction uses the rq At M eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/TheoremZeroOfInputs.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/TheoremZeroOfInputs.lean#L32-L35

import Definitions.hex_20.hex_df.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfRefinedInputs
import Definitions.hex_4c.hex_e7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfInputs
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
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
variable {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.rqAtM_eq_zero {large₂ : SizeData₂ D} {G : GlobalFamilyData X ka wL wF} {S : Scal B} {CRm : ℝ} {T : ℕ} {c Ch Ah : ℝ}
    (hj : D.R.m ≤ j) (tQ : G.TiedQ large₂ S CRm T c Ch Ah) : G.rq = 0 := by sorry

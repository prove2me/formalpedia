-- Prove2me | Theorems.hex_3a.hex_df.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_pvs_dimY_pos
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.pvs_dimY_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:45:10.729138+00:00
-- url     : https://prove2.me/theorems/3adf3764-26ad-4639-b1cc-cffed5805e13
-- title:
--   Etale Weight Gaps: pvs dim Y pos
-- statement:
--   The Etale Weight Gaps construction uses the pvs dim Y pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/PvsDimYPos.lean#L148-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/PvsDimYPos.lean#L148-L162

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_4b.hex_f2.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_QuotientParamNonneg
import Definitions.hex_f3.hex_67.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PvsDimYPos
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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.pvs_dimY_pos (D : D7) {j : ℕ} (h1 : 1 ≤ j) : 1 ≤ WeightFamilies.dimY D j := by sorry

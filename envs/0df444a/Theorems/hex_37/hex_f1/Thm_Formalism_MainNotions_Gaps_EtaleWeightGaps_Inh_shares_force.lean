-- Prove2me | Theorems.hex_37.hex_f1.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_shares_force
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.shares_force
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:20:22.222166+00:00
-- url     : https://prove2.me/theorems/37f1b8e2-6f1a-5968-a225-be931388e94c
-- title:
--   Inh: shares force
-- statement:
--   The Inh construction uses the shares force property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/SubsingletonQuotientOfIdealEqTop.lean#L54-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/SubsingletonQuotientOfIdealEqTop.lean#L54-L76

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.shares_force (d rq rz del R Dm T : ℕ) (hcount : d ≤ rq + R * del + rz)
    (hrz : (rz : ℝ) ≤ 22 * (Dm : ℝ) ^ 2 * d / T) (hrq : (rq : ℝ) ≤ 22 * (Dm : ℝ) ^ 2 * d / T)
    (hT : 44 * Dm ^ 2 < T) :
    (1 ≤ d → 1 ≤ del) ∧ (1 - 44 * (Dm : ℝ) ^ 2 / T) * d ≤ R * del := by sorry

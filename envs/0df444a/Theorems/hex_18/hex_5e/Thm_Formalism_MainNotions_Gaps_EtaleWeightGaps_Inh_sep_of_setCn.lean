-- Prove2me | Theorems.hex_18.hex_5e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_sep_of_setCn
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.sep_of_setCn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:45:53.593302+00:00
-- url     : https://prove2.me/theorems/185e43f7-be3b-5610-ba3f-a328de01cef9
-- title:
--   Inh: sep of set Cn
-- statement:
--   The Inh construction uses the sep of set Cn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/SubsingletonQuotientOfIdealEqTop.lean#L845-L883
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/SubsingletonQuotientOfIdealEqTop.lean#L845-L883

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
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.sep_of_setCn {large₂ : SizeData₂ D} {j : ℕ} (τ0 : D.what₂.Tau) {CK C1 : ℝ} {ka wL wF : WeightFamilies.Wt D j} {T nP nW : ℕ}
    {h0 : ℝ} (h : SetCn large₂ B CK C1 ka wL wF T nP nW h0) :
    (wL.aP τ0 (lastP D j) : ℤ) * wF.n < (wL.n : ℤ) * wF.aP τ0 (lastP D j) := by sorry

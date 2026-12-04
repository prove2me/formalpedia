-- Prove2me | Theorems.hex_1f.hex_f1.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_not_hypC_Rt
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.not_hypC_Rt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:15:45.402156+00:00
-- url     : https://prove2.me/theorems/1ff11007-4aa0-5d42-8312-33df36375897
-- title:
--   Inh: not hyp C Rt
-- statement:
--   The Inh construction uses the not hyp C Rt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/SubsingletonQuotientOfIdealEqTop.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/SubsingletonQuotientOfIdealEqTop.lean#L46-L52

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.not_hypC_Rt (s : ℕ) (hR : D.R = Formalism.MainNotions.Inhab.Rt s) {large₂ : SizeData₂ D} {X : PJ D B P j} {H : KHyp}
    {C2 A2 CR CT : ℝ} {S : Scal B} {ka wL wF : WeightFamilies.Wt D j} {T nP nW : ℕ} {h0 : ℝ}
    {nus : HeightOneSpectrum (𝓞 B.KO) → ℝ} : ¬ HypC large₂ X H C2 A2 CR 0 CT S ka wL wF T nP nW h0 nus := by sorry

-- Prove2me | Theorems.hex_3b.hex_2a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_rhoK_Zg
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.rhoK_Zg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:58:48.679336+00:00
-- url     : https://prove2.me/theorems/3b2a467a-fc3b-5f08-8d3b-32c735723e03
-- title:
--   Etale Weight Gaps: rho K Zg
-- statement:
--   The Etale Weight Gaps construction uses the rho K Zg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/GeneratorsLeRestrictedSpan.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/GeneratorsLeRestrictedSpan.lean#L16-L28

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.rhoK_Zg (hDT : WeightFamilies.dimY D j ≤ T) (hal : ∀ k, ∑ i, G.alz k i = a0 D j T)
    {f : ↥(Vw X la G.N (addL wF wL T))} (hf : f ∈ Zg G la) : rhoK X la G.w wF (a0 D j T) T f = 0 := by sorry

-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.ZK_le_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:17:54.518768+00:00
-- url     : https://prove2.me/submissions/49ff51c9-7924-4123-afad-82cc77351dd6

import Definitions.hex_f4.hex_53.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ReductionUniformizerSmulMem
import Definitions.hex_a1.hex_e8.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_GeneratorsLeRestrictedSpan
import Theorems.hex_3b.hex_2a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_rhoK_Zg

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
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (hDT : WeightFamilies.dimY D j ≤ T) (hal : ∀ k, ∑ i, G.alz k i = a0 D j T) :
    ZK G la ≤ LinearMap.ker (rhoK X la G.w wF (a0 D j T) T) :=
  Submodule.span_le.2 fun _ hf => rhoK_Zg G la hDT hal hf
end Formalism.MainNotions.Gaps.EtaleWeightGaps

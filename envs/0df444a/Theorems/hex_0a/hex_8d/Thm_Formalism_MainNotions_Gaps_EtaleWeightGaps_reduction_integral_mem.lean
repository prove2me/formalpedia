-- Prove2me | Theorems.hex_0a.hex_8d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_reduction_integral_mem
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.reduction_integral_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:58:44.723164+00:00
-- url     : https://prove2.me/theorems/0a8d5a98-0d06-5955-bca2-e43bec9abc19
-- title:
--   Etale Weight Gaps: reduction integral mem
-- statement:
--   The Etale Weight Gaps construction uses the reduction integral mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ReductionUniformizerSmulMem.lean#L209-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ReductionUniformizerSmulMem.lean#L209-L221

import Definitions.hex_94.hex_ed.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ZeroGeneratorsLeThetaSpan
import Definitions.hex_55.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseOrdBd
import Definitions.hex_6f.hex_b8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HassePresH
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Definitions.hex_f4.hex_53.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ReductionUniformizerSmulMem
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
variable {X : PJ D B P j} {wL wF : WeightFamilies.Wt D j} {T : ℕ} {G : GlobalFamilyData X (addL wF wL T) wL wF}
  {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G la) (S : Scal B)

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.reduction_integral_mem (hC : Q.InCurve) (hT : Q.InTie S) (hw : ∀ k, G.w k ∈ X.WWc S.sW wL)
    {x : ↥(Vw X la G.N (addL wF wL T))} (hx : x ∈ M1 X la G.N (addL wF wL T)) :
    rhoO G la x ∈ Q.AAp T (Q.mm S T 0) := by sorry

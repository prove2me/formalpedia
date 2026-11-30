-- Prove2me | Theorems.hex_1f.hex_5d.Thm_PI_PoleLengthCount_rD_sum
-- name    : PI.PoleLengthCount.rD_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:45:34.065702+00:00
-- url     : https://prove2.me/theorems/1f5db0aa-fdda-593a-98c7-4b086906d381
-- title:
--   Pole Length Count: r D sum
-- statement:
--   The Pole Length Count construction uses the r D sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/LeOrdASmulOsK.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/LeOrdASmulOsK.lean#L33-L35

import Definitions.hex_e4.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_RestrictedDerivativeLinear
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Definitions.hex_81.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LeOrdASmulOsK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps Finset.HasAntidiagonal
open PI PI.PoleLengthCount
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
variable (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO))

theorem PI.PoleLengthCount.rD_sum (β : Idx D j G.N →₀ ℕ) {ι : Type*} (s : Finset ι) (f : ι → ↥(HK X la G.w wF)) :
    rD G la β (∑ i ∈ s, f i) = ∑ i ∈ s, rD G la β (f i) := by sorry

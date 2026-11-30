-- Prove2me | Theorems.hex_2e.hex_06.Thm_PI_PoleLengthCount_le_ordA_smul_OsK
-- name    : PI.PoleLengthCount.le_ordA_smul_OsK
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:45:26.205929+00:00
-- url     : https://prove2.me/theorems/2e06d709-33a0-5a9b-9b6a-3d6528d6bb8f
-- title:
--   Pole Length Count: le ord A smul Os K
-- statement:
--   The Pole Length Count construction uses the le ord A smul Os K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/LeOrdASmulOsK.lean#L93-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/LeOrdASmulOsK.lean#L93-L100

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
variable {G : GlobalFamilyData X ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G la)

theorem PI.PoleLengthCount.le_ordA_smul_OsK (hC : Q.InCurve) (ζ : PtsG G la) (a : OsK X la G.w) (ha : 0 ≤ ord (unifO X la G.N) ζ a)
    (v : SectionSheafQuotient X la G.w wF) (t : WithTop ℤ) (h : t ≤ Q.ordA ζ v) : t ≤ Q.ordA ζ (a • v) := by sorry

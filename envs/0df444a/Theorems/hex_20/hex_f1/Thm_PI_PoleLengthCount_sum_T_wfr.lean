-- Prove2me | Theorems.hex_20.hex_f1.Thm_PI_PoleLengthCount_sum_T_wfr
-- name    : PI.PoleLengthCount.sum_T_wfr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:48:41.514949+00:00
-- url     : https://prove2.me/theorems/20f161bb-0985-5e17-a7f5-fd7c86f77a1a
-- title:
--   Pole Length Count: sum T wfr
-- statement:
--   The Pole Length Count construction uses the sum T wfr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/UnitCols.lean#L21-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/UnitCols.lean#L21-L37

import Definitions.hex_ad.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_AssembleAlt
import Definitions.hex_50.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanGeneratorsAlt
import Definitions.hex_ec.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_UnitCols
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PI PI.PoleLengthCount
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}

theorem PI.PoleLengthCount.sum_T_wfr (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) :
    ∑ col, algebraMap (Kp X la G.N) ↥(Frac0 X la G.w)
      (algebraMap (Op X la G.N) (Kp X la G.N) (Tv X la G.N ((0 : Fin (WeightFamilies.dimY D j + 1)), col))) *
        PoleLengthBounds.wfr G la col = 1 := by sorry

-- Prove2me | Theorems.hex_2f.hex_de.Thm_PI_PoleLengthCount_hasse_single_sfr
-- name    : PI.PoleLengthCount.hasse_single_sfr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:48:42.669877+00:00
-- url     : https://prove2.me/theorems/2fde513e-38fe-54af-8c0c-f270253913ef
-- title:
--   Pole Length Count: hasse single sfr
-- statement:
--   The Pole Length Count construction uses the hasse single sfr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/YmDeriv.lean#L122-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/YmDeriv.lean#L122-L130

import Definitions.hex_0f.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_YmDerivSt
import Definitions.hex_8b.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorRep
import Definitions.hex_09.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_YmDeriv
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
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}

theorem PI.PoleLengthCount.hasse_single_sfr (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) (jj : Fin G.N)
    (l : Fin (WeightFamilies.dimY D j)) :
    hasse X la G.w (Finsupp.single ((l.succ, jj) : Idx D j G.N) 1)
        ((sfr X la G.w l.succ : ↥(Frac0 X la G.w)) : Lw X la G.w) =
      ((PoleLengthBounds.wfr G la jj : ↥(Frac0 X la G.w)) : Lw X la G.w) := by sorry

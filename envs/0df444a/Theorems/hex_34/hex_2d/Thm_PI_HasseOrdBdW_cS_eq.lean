-- Prove2me | Theorems.hex_34.hex_2d.Thm_PI_HasseOrdBdW_cS_eq
-- name    : PI.HasseOrdBdW.cS_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:42:36.516764+00:00
-- url     : https://prove2.me/theorems/342d74af-a25a-5d86-b7a5-9aca090aa155
-- title:
--   Hasse Ord Bd W: c S eq
-- statement:
--   The Hasse Ord Bd W construction uses the c S eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HasseOrderBound/CompositionalInverseSymm.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HasseOrderBound/CompositionalInverseSymm.lean#L24-L28

import Definitions.hex_52.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_Development
import Definitions.hex_70.hex_2e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TayInvPow
import Definitions.hex_e0.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_CompositionalInverseSymm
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
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps MvPowerSeries
open PI PI.HasseOrdBdW
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)

theorem PI.HasseOrdBdW.cS_eq (p : Idx D j N) : cS X la w p =
    if p.1 = 0 then algebraMap (Rp X la N) (Lc X la w) (emb X la N (X.inc wL (w p.2))) else 0 := by sorry

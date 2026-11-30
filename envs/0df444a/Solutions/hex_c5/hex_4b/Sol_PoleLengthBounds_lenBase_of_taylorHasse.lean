-- Prove2me | solution 1 for PoleLengthBounds.lenBase_of_taylorHasse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:17:03.200903+00:00
-- url     : https://prove2.me/submissions/448daa65-bc5a-442f-8d87-78a673b02775

import Definitions.hex_f2.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_LenBaseOf
import Definitions.hex_97.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_HasseMemHK
import Definitions.hex_56.hex_b1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FiltLenF
import Definitions.hex_91.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SumAntidiagonalTuple
import Definitions.hex_8b.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorRep
import Definitions.hex_84.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_HasseSmul
import Definitions.hex_84.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_HasseVan
import Definitions.hex_ac.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_Column
import Definitions.hex_e6.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_UInjOfColumn
import Definitions.hex_24.hex_50.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_HasseOpSmul
import Definitions.hex_06.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_Assembly
import Theorems.hex_09.hex_37.Thm_PoleLengthBounds_lenBase_of_steps
import Theorems.hex_0e.hex_8e.Thm_PoleLengthBounds_aaRep_holds
import Theorems.hex_16.hex_58.Thm_PoleLengthBounds_column_holds
import Theorems.hex_1d.hex_c5.Thm_PoleLengthBounds_hasseSmul_holds
import Theorems.hex_f3.hex_32.Thm_PoleLengthBounds_hasseVan_holds
import Theorems.hex_87.hex_d0.Thm_PoleLengthBounds_taylorRep_holds
import Theorems.hex_74.hex_d5.Thm_PoleLengthBounds_uBall_of_column
import Theorems.hex_42.hex_46.Thm_PoleLengthBounds_uInj_of_column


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
open PoleLengthBounds
namespace PoleLengthBounds
theorem _root_.solution (hTH : TaylorHasse) :
    ∀ {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j},
      LenBase (X := X) (ka := ka) (wL := wL) (wF := wF) :=
  lenBase_of_steps taylorRep_holds hTH hasseSmul_holds hasseVan_holds (uInj_of_column column_holds)
    (uBall_of_column column_holds) aaRep_holds
end PoleLengthBounds

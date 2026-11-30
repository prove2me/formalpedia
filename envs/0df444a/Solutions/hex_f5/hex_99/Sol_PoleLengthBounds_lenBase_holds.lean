-- Prove2me | solution 1 for PoleLengthBounds.lenBase_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:41:40.354133+00:00
-- url     : https://prove2.me/submissions/03d29736-99cb-4c19-bece-7265fe7cc734

import Definitions.hex_06.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_Assembly
import Definitions.hex_d4.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorHasse
import Definitions.hex_8d.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_LenBaseHolds
import Theorems.hex_c5.hex_4b.Thm_PoleLengthBounds_lenBase_of_taylorHasse
import Theorems.hex_79.hex_f9.Thm_PoleLengthBounds_taylorHasse_holds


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
theorem _root_.solution :
    ∀ {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j},
      LenBase (X := X) (ka := ka) (wL := wL) (wF := wF) :=
  lenBase_of_taylorHasse taylorHasse_holds
end PoleLengthBounds

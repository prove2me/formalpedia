-- Prove2me | solution 2 for WlocSk.NB.continuous_dlt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T14:23:44.93019+00:00
-- url     : https://prove2.me/submissions/0e894684-3c82-4b5a-8367-fb9a82c82b9c

import Definitions.hex_3e.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilpotentChartRightInverse
import Definitions.hex_b6.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerShearHaar_MeasurePreservingOfCard
import Definitions.hex_cd.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NShear
import Theorems.hex_a5.hex_ad.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_add
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_51.hex_c5.Thm_WlocSk_NB_continuous_cE
import Theorems.hex_be.hex_02.Thm_WlocSk_NB_continuous_cF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants MeasureTheory
noncomputable section
open WlocSk WlocSk.NB
variable {k r : ℕ}
namespace WlocSk.NB
theorem _root_.solution (m₀ : Mx k r) : Continuous (dlt m₀) :=
  continuous_cF.matrix_conjTranspose.matrix_mul (continuous_const.matrix_mul
    ((continuous_const.matrix_mul continuous_cE).add (continuous_const.matrix_mul continuous_cF)))
end WlocSk.NB

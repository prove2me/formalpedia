-- Prove2me | solution 1 for MassDataIdxSteps.stAdaptBasisA_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:00:57.644269+00:00
-- url     : https://prove2.me/submissions/e5f03b9c-200d-4b68-8f49-05a87c776af3

import Definitions.hex_6f.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MatRMulMatC
import Definitions.hex_d5.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ReductionImageOfBasis
import Definitions.hex_26.hex_69.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ReductionImageEveryPlace
import Theorems.hex_65.hex_7b.Thm_MassDataIdxSteps_adaptA_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
namespace MassDataIdxSteps
theorem _root_.solution {D : D7} (X : HidaSetting D) (p : TypX X) : StAdaptBasisA X p :=
  adaptA_holds X p
end MassDataIdxSteps

-- Prove2me | solution 1 for LocMassOrdSF.isOpen_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:36:57.634645+00:00
-- url     : https://prove2.me/submissions/a35cc196-a48a-4d2a-bd36-f436e2d14899

import Definitions.hex_f5.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_Development
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_7a.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_SelfDualMeasureSFinite
import Theorems.hex_b5.hex_2e.Thm_LocMassOrdSF_isOpen_units_Fv
import Theorems.hex_b3.hex_23.Thm_LocMassOrdSF_lip_field
import Theorems.hex_f8.hex_2e.Thm_LocMassOrdSF_isOpen_linIndep
import Theorems.hex_95.hex_82.Thm_LocMassOrdSF_finDim_FE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LocMassOrdSF
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory
  NumberField IsDedekindDomain Topology Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace LocMassOrdSF
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (n a : ℕ) :
    IsOpen (IndepV (E := E) (n := n) v a) := by
  haveI : FiniteDimensional F E := finDim_FE
  exact isOpen_linIndep (Module.finBasis F E) (Fv F v) (isOpen_units_Fv v) (lip_field _)
end LocMassOrdSF

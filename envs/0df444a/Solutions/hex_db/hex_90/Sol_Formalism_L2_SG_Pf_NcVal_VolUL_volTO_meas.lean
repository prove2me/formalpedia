-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.VolUL.volTO_meas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:36:30.821169+00:00
-- url     : https://prove2.me/submissions/ccd9df18-29d4-4f42-9fba-2abbb2a525ee

import Mathlib
import Definitions.hex_d2.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUHaar
import Definitions.hex_0f.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolTProd
import Definitions.hex_6d.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolULeaf
import Theorems.hex_17.hex_83.Thm_Formalism_L2_SG_Pf_NcVal_VolUL_volTO_eq
import Theorems.hex_33.hex_2a.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_isOpen_oev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.VolUL
open Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.LocVol Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory NumberField IsDedekindDomain
open scoped ENNReal NNReal TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (ψ : AddChar (AF F) ℂ) (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.SG.Pf.NcVal.VolUL
theorem _root_.solution (ι : Type) [Fintype ι] : MeasurableSet (VolTO (E := E) v ι) := by
  rw [volTO_eq]
  exact MeasurableSet.univ_pi fun _ => (PI.UnitaryGroupMassFormula.LocJacTyp.Sd.isOpen_oev (E := E) v).measurableSet
end Formalism.L2.SG.Pf.NcVal.VolUL

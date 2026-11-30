-- Prove2me | solution 1 for PI.OmLocU.SdB.b_sc_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:24:36.309998+00:00
-- url     : https://prove2.me/submissions/fad6527f-2dae-4e48-8af1-c556df35ca18

import Mathlib
import Definitions.hex_8a.hex_db.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_ProdEta
import Definitions.hex_c0.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_TraceEqAdd
import Theorems.hex_af.hex_4b.Thm_PI_OmLocU_SdB_b_smul_mem
import Theorems.hex_1f.hex_ed.Thm_PI_OmLocU_SdB_b_one_mem
import Theorems.hex_9d.hex_98.Thm_PI_OmLocU_SdB_b_sc_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.SdB
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (v : HeightOneSpectrum (𝓞 F))
namespace PI.OmLocU.SdB
theorem _root_.solution {c : Fv F v} (hc : c ∈ v.adicCompletionIntegers F) : sc (E := E) v c ∈ OEv (E := E) v := by
  rw [b_sc_eq, Algebra.algebraMap_eq_smul_one]
  exact b_smul_mem v hc (b_one_mem v)
end PI.OmLocU.SdB

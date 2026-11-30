-- Prove2me | solution 1 for MassDataMassesW.SplitW.continuous_QQ_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:27:18.927061+00:00
-- url     : https://prove2.me/submissions/9788ef28-a1c7-45a5-a872-fde02b997a98

import Mathlib
import Definitions.hex_8b.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_StrongApproxN
import Definitions.hex_dc.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ProdFirstProjectionSmul
import Theorems.hex_ff.hex_60.Thm_MassDataMassesW_SplitW_QQ_symm_eq_add
import Theorems.hex_be.hex_bf.Thm_MassDataMassesW_SplitW_continuous_first_factor_incl
import Theorems.hex_c7.hex_38.Thm_MassDataMassesW_SplitW_continuous_second_factor_incl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataMassesW MassDataMassesW.SplitW
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable (R1 R2 : Type) [CommRing R1] [Algebra F R1] [CommRing R2] [Algebra F R2]
variable [TopologicalSpace R1] [TopologicalSpace R2]
namespace MassDataMassesW.SplitW
theorem _root_.solution : Continuous (QQ (F := F) (E := E) R1 R2).symm := by
  have h : ⇑(QQ (F := F) (E := E) R1 R2).symm = fun p => j1 R1 R2 p.1 + j2 R1 R2 p.2 :=
    funext (QQ_symm_eq_add R1 R2)
  rw [h]
  exact ((continuous_first_factor_incl R1 R2).comp continuous_fst).add ((continuous_second_factor_incl R1 R2).comp continuous_snd)
end MassDataMassesW.SplitW

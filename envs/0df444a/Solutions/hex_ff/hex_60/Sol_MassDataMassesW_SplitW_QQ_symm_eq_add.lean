-- Prove2me | solution 1 for MassDataMassesW.SplitW.QQ_symm_eq_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:57:54.946194+00:00
-- url     : https://prove2.me/submissions/92a0a546-cc2b-4896-b69a-1ad81f90990d

import Mathlib
import Definitions.hex_8b.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_StrongApproxN
import Definitions.hex_dc.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ProdFirstProjectionSmul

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
namespace MassDataMassesW.SplitW
theorem _root_.solution (p : (R1 ⊗[F] E) × (R2 ⊗[F] E)) :
    (QQ R1 R2).symm p = j1 R1 R2 p.1 + j2 R1 R2 p.2 := by
  rw [j1, j2, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
end MassDataMassesW.SplitW

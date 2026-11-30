-- Prove2me | solution 1 for MassDataMassesW.NLev.sigR_inclE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:09:21.390076+00:00
-- url     : https://prove2.me/submissions/c40f6fb6-620c-4d47-81e4-80d45268d0bb

import Mathlib
import Definitions.hex_8b.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_StrongApproxN
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_a9.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SigROneTmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open Matrix
open MassDataMassesW MassDataMassesW.NLev
variable (I : AutInst)
namespace MassDataMassesW.NLev
theorem _root_.solution (e : I.E) :
    Formalism.UG.sigR I.cm.sig (Af I.F) (Formalism.UG.inclE (F := I.F) (Af I.F) e) =
      Formalism.UG.inclE (F := I.F) (Af I.F) (star e) := by
  show Algebra.TensorProduct.map I.cm.sig (AlgHom.id I.F (Af I.F)) (e ⊗ₜ[I.F] (1 : Af I.F)) =
    star e ⊗ₜ[I.F] (1 : Af I.F)
  rw [Algebra.TensorProduct.map_tmul, map_one]
  rfl
end MassDataMassesW.NLev

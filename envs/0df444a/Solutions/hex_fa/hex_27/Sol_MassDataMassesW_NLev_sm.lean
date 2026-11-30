-- Prove2me | solution 1 for MassDataMassesW.NLev.sm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:14:16.165085+00:00
-- url     : https://prove2.me/submissions/13c06778-c1f2-4058-9d97-7ae10b9ec869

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
theorem _root_.solution {P : Submodule (IntAf I.F I.E) (VA I)} {t : I.E ⊗[I.F] Af I.F} (ht : t ∈ IntAf I.F I.E)
    {v : VA I} (hv : v ∈ P) : t • v ∈ P :=
  P.smul_mem ⟨t, ht⟩ hv
end MassDataMassesW.NLev

-- Prove2me | solution 1 for MassDataMassesW.NLev.Kset_Lf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:58:16.623128+00:00
-- url     : https://prove2.me/submissions/64c3c590-2c95-41d6-8e34-e2e4ba2b9f2c

import Mathlib
import Definitions.hex_a9.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SigROneTmul
import Definitions.hex_47.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_FmatInvMul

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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MassDataMassesW MassDataMassesW.NLev
variable {I : AutInst}
namespace MassDataMassesW.NLev
theorem _root_.solution {x : I.Gf} (hx : x ∈ I.Kset) : ∀ v ∈ I.Lf, I.fmat x *ᵥ v ∈ I.Lf := by
  intro v hv
  have h : ∀ w, w ∈ I.Lf ↔ I.fmat x *ᵥ w ∈ I.Lf := hx
  exact (h v).1 hv
end MassDataMassesW.NLev

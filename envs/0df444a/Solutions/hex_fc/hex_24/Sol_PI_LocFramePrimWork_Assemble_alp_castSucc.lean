-- Prove2me | solution 1 for PI.LocFramePrimWork.Assemble_alp_castSucc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:27:59.578872+00:00
-- url     : https://prove2.me/submissions/c7412872-21ef-4bfa-a596-3837edc9d88c

import Definitions.hex_d8.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalPrimitiveFrame_StepsTop
import Definitions.hex_c4.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalPrimitiveFrame_Assemble

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocFramePrimWork
open NumberField IsDedekindDomain PI.LocFramePrim
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
namespace PI.LocFramePrimWork
theorem _root_.solution {r : ℕ} (a : Fin r) :
    alp v r (Fin.castSucc a) = (dV v)⁻¹ ^ (r - (a : ℕ)) := by
  simp [alp, a.isLt]
end PI.LocFramePrimWork

-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaLUniq.LR.Xsp_le_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:07:24.456066+00:00
-- url     : https://prove2.me/submissions/6822610b-ff1b-4b92-8d82-7c04fc7d72b4

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_ad.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_LineReduce
import Theorems.hex_1a.hex_95.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_LR_mem_orth_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
open PI.UnitaryGroupMassFormula.BetaLUniq.LR
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace PI.UnitaryGroupMassFormula.BetaLUniq.LR
theorem _root_.solution {r : ℕ} {T : E} (F : LFlag S r T) : Xsp F ≤ orth S (Xsp F) := by
  show Submodule.span E (Set.range F.fl.e) ≤ orth S (Submodule.span E (Set.range F.fl.e))
  rw [Submodule.span_le]
  rintro _ ⟨b, rfl⟩
  rw [SetLike.mem_coe, mem_orth_span]
  rintro _ ⟨a, rfl⟩
  exact F.fl.e_iso a b
end PI.UnitaryGroupMassFormula.BetaLUniq.LR

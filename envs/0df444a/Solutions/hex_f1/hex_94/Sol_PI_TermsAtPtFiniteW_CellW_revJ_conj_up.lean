-- Prove2me | solution 1 for PI.TermsAtPtFiniteW.CellW.revJ_conj_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:35:26.85847+00:00
-- url     : https://prove2.me/submissions/581a99ff-6df4-4201-afee-1fe5fada0f24

import Mathlib
import Definitions.hex_c8.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CellBase
import Definitions.hex_0a.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CellBlock
import Theorems.hex_29.hex_30.Thm_PI_TermsAtPtFiniteW_CellW_revJ_mul_apply
import Theorems.hex_52.hex_62.Thm_PI_TermsAtPtFiniteW_CellW_mul_revJ_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermsAtPtFiniteW PI.TermsAtPtFiniteW.CellW
open NumberField Formalism.MainNotions.S Matrix
variable {E : Type} [Field E] [NumberField E]
variable {K : Type*} [Field K] {s : ℕ}
namespace PI.TermsAtPtFiniteW.CellW
theorem _root_.solution {L : Matrix (Fin s) (Fin s) K} (hL : IsLoUni L) : IsUpUni (revJ K s * L * revJ K s) := by
  intro i j
  rw [mul_revJ_apply, revJ_mul_apply]
  refine ⟨fun h => (hL _ _).1 (Fin.rev_lt_rev.mpr h), fun h => (hL _ _).2 (by rw [h])⟩
end PI.TermsAtPtFiniteW.CellW

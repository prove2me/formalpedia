-- Prove2me | Theorems.hex_0e.hex_e6.Thm_GlobalTheory_XiQuotient_ainf_complete
-- name    : GlobalTheory.XiQuotient.ainf_complete
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:45:57.669868+00:00
-- url     : https://prove2.me/theorems/0ee63ca3-da9e-510d-91cc-5a5dd5843447
-- title:
--   Xi Quotient: ainf complete
-- statement:
--   The Xi Quotient construction uses the ainf complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TensorQuotientTorsionFreeComplete.lean#L167-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TensorQuotientTorsionFreeComplete.lean#L167-L171

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_33.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorQuotientTorsionFreeComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
noncomputable section
open GlobalTheory GlobalTheory.XiQuotient
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.XiQuotient.ainf_complete : IsAdicComplete (Ideal.span {(l : ℤ_[l])}) (Ainf l) := by sorry

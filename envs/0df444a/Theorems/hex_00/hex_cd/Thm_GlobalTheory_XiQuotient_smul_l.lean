-- Prove2me | Theorems.hex_00.hex_cd.Thm_GlobalTheory_XiQuotient_smul_l
-- name    : GlobalTheory.XiQuotient.smul_l
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T20:03:35.46296+00:00
-- url     : https://prove2.me/theorems/00cd4776-996e-4c0f-8dd7-74b09f0535aa
-- title:
--   Xi Quotient: smul l
-- statement:
--   The Xi Quotient construction uses the smul l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TensorQuotientTorsionFreeComplete.lean#L164-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TensorQuotientTorsionFreeComplete.lean#L164-L165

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

theorem GlobalTheory.XiQuotient.smul_l (x : Ainf l) : (l : ℤ_[l]) • x = (l : Ainf l) * x := by sorry

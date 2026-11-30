-- Prove2me | Theorems.hex_41.hex_b2.Thm_GlobalTheory_XiQuotient_smodEq_iff
-- name    : GlobalTheory.XiQuotient.smodEq_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:45:32.389189+00:00
-- url     : https://prove2.me/theorems/41b2d9ca-5005-4ecf-8c26-4fee9e2f4588
-- title:
--   Xi Quotient: smod Eq iff
-- statement:
--   The Xi Quotient construction uses the smod Eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TensorQuotientTorsionFreeComplete.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TensorQuotientTorsionFreeComplete.lean#L14-L18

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
variable {R : Type} [CommRing R] (π : R)

theorem GlobalTheory.XiQuotient.smodEq_iff {M : Type} [AddCommGroup M] [Module R M] (n : ℕ) (x y : M) :
    x ≡ y [SMOD (Ideal.span {π} ^ n • ⊤ : Submodule R M)] ↔ ∃ z : M, π ^ n • z = x - y := by sorry

-- Prove2me | Theorems.hex_1b.hex_48.Thm_GlobalTheory_XiQuotient_tensor_quotient_torsionFree_complete
-- name    : GlobalTheory.XiQuotient.tensor_quotient_torsionFree_complete
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:50:32.128052+00:00
-- url     : https://prove2.me/theorems/1b486cb9-7171-5688-8f8f-6c1e8b41a3ca
-- title:
--   Xi Quotient: tensor quotient torsion Free complete
-- statement:
--   The Xi Quotient construction uses the tensor quotient torsion Free complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TensorQuotientTorsionFreeComplete.lean#L240-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TensorQuotientTorsionFreeComplete.lean#L240-L262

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

theorem GlobalTheory.XiQuotient.tensor_quotient_torsionFree_complete : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l)
    (AI : LocAinf l P) (a b : ℤ), a ≤ b → ∀ (T : Type) [AddCommGroup T] [Module ℤ_[l] T]
    [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T],
    NoZeroSMulDivisors ℤ_[l] (TensorProduct ℤ_[l] T (Qab (AinfSub l) (xiU AI) a b)) ∧
      IsAdicComplete (Ideal.span {(l : ℤ_[l])})
        (TensorProduct ℤ_[l] T (Qab (AinfSub l) (xiU AI) a b)) := by sorry

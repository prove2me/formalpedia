-- Prove2me | Theorems.hex_44.hex_05.Thm_PI_HermLatFin_UnitaryGroupMassFormula_isUJ_of_isom
-- name    : PI.HermLatFin.UnitaryGroupMassFormula.isUJ_of_isom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T08:06:03.453726+00:00
-- url     : https://prove2.me/theorems/440575b6-bc46-4ff3-b56d-6db7f76c6964
-- title:
--   Unitary Group Mass Formula: is UJ of isom
-- statement:
--   The Unitary Group Mass Formula construction uses the is UJ of isom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HermitianLatticeFiniteness/HformTracePos.lean#L110-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HermitianLatticeFiniteness/HformTracePos.lean#L110-L123

import Definitions.hex_8a.hex_60.Def_Formalism_PeriodIntegrals_HermLatFin
import Definitions.hex_a5.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianLatticeFiniteness_HformTracePos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open scoped ComplexOrder
noncomputable section
open PI PI.HermLatFin PI.HermLatFin.UnitaryGroupMassFormula
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E] {n : ℕ}

theorem PI.HermLatFin.UnitaryGroupMassFormula.isUJ_of_isom (σ : E →+* E) (hst : ∀ a : E, star a = σ a)
    (J : Matrix (Fin n) (Fin n) E) (g : (Fin n → E) →ₗ[E] (Fin n → E))
    (hg : ∀ x y, hform J (g x) (g y) = hform J x y) :
    IsUJ σ J (LinearMap.toMatrix' g) := by sorry

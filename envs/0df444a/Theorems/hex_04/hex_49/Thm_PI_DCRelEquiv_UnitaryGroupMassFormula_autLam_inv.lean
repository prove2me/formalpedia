-- Prove2me | Theorems.hex_04.hex_49.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_autLam_inv
-- name    : PI.DCRelEquiv.UnitaryGroupMassFormula.autLam_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:23:06.983139+00:00
-- url     : https://prove2.me/theorems/04497087-2b00-573f-a2a9-ff33f4b93823
-- title:
--   Unitary Group Mass Formula: aut Lam inv
-- statement:
--   The Unitary Group Mass Formula construction uses the aut Lam inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RelativeEquivalence/DCRelEquivAllHolds.lean#L85-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RelativeEquivalence/DCRelEquivAllHolds.lean#L85-L87

import Mathlib
import Definitions.hex_3a.hex_0e.Def_Formalism_PeriodIntegrals_DCRelEquiv
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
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
open PI PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
variable {Λ : Submodule (𝓞 E) S.V}

theorem PI.DCRelEquiv.UnitaryGroupMassFormula.autLam_inv {n : S.V ≃ₗ[E] S.V} (hn : IsAutLam S Λ n) : IsAutLam S Λ n⁻¹ := by sorry

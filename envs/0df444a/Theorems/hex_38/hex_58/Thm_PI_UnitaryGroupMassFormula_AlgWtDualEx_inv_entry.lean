-- Prove2me | Theorems.hex_38.hex_58.Thm_PI_UnitaryGroupMassFormula_AlgWtDualEx_inv_entry
-- name    : PI.UnitaryGroupMassFormula.AlgWtDualEx.inv_entry
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:36:03.061571+00:00
-- url     : https://prove2.me/theorems/38582668-45eb-45ef-87f3-7aa034dffbf3
-- title:
--   Alg Wt Dual Ex: inv entry
-- statement:
--   The Alg Wt Dual Ex construction uses the inv entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeightDualExistence/AlgDualCore.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeightDualExistence/AlgDualCore.lean#L30-L37

import Definitions.hex_84.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualExistence_Development
import Definitions.hex_33.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualExistence_AlgDualCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.AlgWtDualEx
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP
variable (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ)
variable {L n}

theorem PI.UnitaryGroupMassFormula.AlgWtDualEx.inv_entry (γ₀ : GL (Fin n) L) (hγ : γ₀ ∈ GQ0 L n) (k l : Fin n) :
    ((γ₀⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) k l =
      (IsCMField.complexConj L : L →+* L) ((γ₀ : Matrix (Fin n) (Fin n) L) l k) := by sorry

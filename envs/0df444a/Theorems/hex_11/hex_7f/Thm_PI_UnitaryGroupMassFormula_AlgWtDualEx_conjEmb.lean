-- Prove2me | Theorems.hex_11.hex_7f.Thm_PI_UnitaryGroupMassFormula_AlgWtDualEx_conjEmb
-- name    : PI.UnitaryGroupMassFormula.AlgWtDualEx.conjEmb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:36:38.717089+00:00
-- url     : https://prove2.me/theorems/117f0529-bc55-4154-bb47-0012bb1d5852
-- title:
--   Alg Wt Dual Ex: conj Emb
-- statement:
--   The Alg Wt Dual Ex construction uses the conj Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeightDualExistence/AlgDualCore.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeightDualExistence/AlgDualCore.lean#L11-L14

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

theorem PI.UnitaryGroupMassFormula.AlgWtDualEx.conjEmb : ConjEmb L := by sorry

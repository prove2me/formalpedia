-- Prove2me | Theorems.hex_43.hex_6d.Thm_P2M_PI_UnitaryGroupMassFormula_BetaLUniq_Xsp_le_UUE__257d80014878
-- name    : P2M_PI_UnitaryGroupMassFormula_BetaLUniq_Xsp_le_UUE__257d80014878
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:39:49.159517+00:00
-- url     : https://prove2.me/theorems/436d80dc-a968-4dfc-a6c5-820239668a93
-- title:
--   P2 M PI Unitary Group Mass Formula Beta LUniq Xsp le UUE  257d80014878: P2 M PI Unitary Group Mass Formula Beta LUniq Xsp le UUE  257d80014878
-- statement:
--   The P2 M PI Unitary Group Mass Formula Beta LUniq Xsp le UUE  257d80014878 construction uses the P2 M PI Unitary Group Mass Formula Beta LUniq Xsp le UUE  257d80014878 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/Lemmas.lean#L95-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/Lemmas.lean#L95-L101

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_44.hex_1b.Def_Lemmata_GeneralBFactThirdRest_Imports
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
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
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)

theorem P2M_PI_UnitaryGroupMassFormula_BetaLUniq_Xsp_le_UUE__257d80014878 (Λ : Submodule (𝓞 E) S.V) (hΛ : Submodule.IsLattice E Λ) {r : ℕ} {T T' : E}
    (F : LFlag S r T) (F' : LFlag S r T') : Xsp F' ≤ UUE Λ F F' := by sorry

alias «PI».«UnitaryGroupMassFormula».«BetaLUniq».«Xsp_le_UUE'» := P2M_PI_UnitaryGroupMassFormula_BetaLUniq_Xsp_le_UUE__257d80014878

-- Prove2me | Theorems.hex_1a.hex_a8.Thm_P2M_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_mem_g__12119bc18023
-- name    : P2M_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_mem_g__12119bc18023
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:51:46.999222+00:00
-- url     : https://prove2.me/theorems/1aa8c6ce-1f7c-5a86-94cf-a7634e24a76e
-- title:
--   P2 M PI Unitary Group Mass Formula Beta LUniq Eig B mem g  12119bc18023: P2 M PI Unitary Group Mass Formula Beta LUniq Eig B mem g  12119bc18023
-- statement:
--   The P2 M PI Unitary Group Mass Formula Beta LUniq Eig B mem g  12119bc18023 construction uses the P2 M PI Unitary Group Mass Formula Beta LUniq Eig B mem g  12119bc18023 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/FlagVectorMemLocalization.lean#L463-L466
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/FlagVectorMemLocalization.lean#L463-L466

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_18.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_EqZeroOfNormLtOne
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
open PI.UnitaryGroupMassFormula.BetaLUniq.EigA
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq PI.UnitaryGroupMassFormula.BetaLUniq.EigB
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {S : HSpace E}
variable (Λ : Submodule (𝓞 E) S.V)
variable {Λ}

theorem P2M_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_mem_g__12119bc18023 (g : ℕ) {x : S.V} (hx : x ∈ Ideal.span {(g : 𝓞 E)} • Λ) : ∃ l ∈ Λ, x = (g : 𝓞 E) • l := by sorry

alias «PI».«UnitaryGroupMassFormula».«BetaLUniq».«EigB».«mem_gΛ» := P2M_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_mem_g__12119bc18023

-- Prove2me | Theorems.hex_2f.hex_a9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_e_mem_loc
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.EigB.e_mem_loc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T20:25:48.339273+00:00
-- url     : https://prove2.me/theorems/2fa93d2b-7d1d-5d3e-91ea-a12d8235cea5
-- title:
--   Eig B: e mem loc
-- statement:
--   The Eig B construction uses the e mem loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/FlagVectorMemLocalization.lean#L147-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/FlagVectorMemLocalization.lean#L147-L157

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

theorem PI.UnitaryGroupMassFormula.BetaLUniq.EigB.e_mem_loc {g r : ℕ} {T : E} {F : LFlag S r T} (hFC : IsFixedConv Λ g F)
    (Q : HeightOneSpectrum (𝓞 E)) (hgQ : (g : 𝓞 E) ∈ Q.asIdeal) (a : Fin r) :
    haveI := Q.isPrime; F.fl.e a ∈ Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal (XLam Λ F) := by sorry

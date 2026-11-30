-- Prove2me | Theorems.hex_11.hex_23.Thm_PI_WwMainW_Lfun_monomial
-- name    : PI.WwMainW.Lfun_monomial
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T08:46:44.617799+00:00
-- url     : https://prove2.me/theorems/11234cb0-63ad-519f-b601-4117f02e9bde
-- title:
--   Ww Main W: Lfun monomial
-- statement:
--   The Ww Main W construction uses the Lfun monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LFunctionMinors/LfunEqOfSubset.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LFunctionMinors/LfunEqOfSubset.lean#L41-L46

import Mathlib
import Definitions.hex_f3.hex_7c.Def_Formalism_PeriodIntegrals_WwMain
import Definitions.hex_5e.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LFunctionMinors_FintypeColChoice
import Definitions.hex_32.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LFunctionMinors_LfunEqOfSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset
noncomputable section
open PI PI.WwMainW
open PI.WwMain PI.WwMain.KM

theorem PI.WwMainW.Lfun_monomial {Lt : Type} (l : ℕ) [Fact l.Prime] (N0 N1 : ℕ)
    (Th : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]) (α : (Lt × Fin N0 × Fin N1) →₀ ℕ) (c : ℂ_[l]) :
    Lfun l N0 N1 Th (monomial α c) = c * wt l N0 N1 Th α := by sorry

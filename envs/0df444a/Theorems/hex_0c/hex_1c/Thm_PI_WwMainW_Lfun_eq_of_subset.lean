-- Prove2me | Theorems.hex_0c.hex_1c.Thm_PI_WwMainW_Lfun_eq_of_subset
-- name    : PI.WwMainW.Lfun_eq_of_subset
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:51:24.03021+00:00
-- url     : https://prove2.me/theorems/0c1c0c35-7c1a-4e7c-bd60-d80422ead721
-- title:
--   Ww Main W: Lfun eq of subset
-- statement:
--   The Ww Main W construction uses the Lfun eq of subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LFunctionMinors/LfunEqOfSubset.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LFunctionMinors/LfunEqOfSubset.lean#L13-L20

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

theorem PI.WwMainW.Lfun_eq_of_subset {Lt : Type} (l : ℕ) [Fact l.Prime] (N0 N1 : ℕ)
    (Th : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]) (P : MvPolynomial (Lt × Fin N0 × Fin N1) ℂ_[l])
    (s : Finset ((Lt × Fin N0 × Fin N1) →₀ ℕ)) (hs : P.support ⊆ s) :
    Lfun l N0 N1 Th P = ∑ α ∈ s, coeff α P * wt l N0 N1 Th α := by sorry

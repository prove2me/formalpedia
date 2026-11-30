-- Prove2me | Theorems.hex_20.hex_34.Thm_PI_HwFix_UnitaryGroupMassFormula_sc_eq_sum
-- name    : PI.HwFix.UnitaryGroupMassFormula.sc_eq_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:23:16.4497+00:00
-- url     : https://prove2.me/theorems/2034cac3-d419-4a32-80ac-680a9de4817e
-- title:
--   Unitary Group Mass Formula: sc eq sum
-- statement:
--   The Unitary Group Mass Formula construction uses the sc eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedVectors/MonomialMemGe.lean#L169-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedVectors/MonomialMemGe.lean#L169-L181

import Mathlib
import Definitions.hex_96.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_MonomialMemGe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open PI PI.HwFix PI.HwFix.UnitaryGroupMassFormula
variable {σ : Type*} {K : Type*} [Field K]

theorem PI.HwFix.UnitaryGroupMassFormula.sc_eq_sum (w : σ → ℕ) (c : K) (F : MvPolynomial σ K) (N : ℕ)
    (hN : ∀ m ∈ F.support, Finsupp.weight w m < N) :
    sc w c F = ∑ k ∈ Finset.range N, c ^ k • weightedHomogeneousComponent w k F := by sorry

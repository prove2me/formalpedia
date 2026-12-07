-- Prove2me | Theorems.hex_30.hex_f0.Thm_GlobalTheory_CrysPrism_GoodX_pow_factorial_dvd
-- name    : GlobalTheory.CrysPrism.GoodX.pow_factorial_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:28:23.193987+00:00
-- url     : https://prove2.me/theorems/30f0d0b6-9efd-5565-a6e8-d684c33601ac
-- title:
--   Good X: pow factorial dvd
-- statement:
--   The Good X construction uses the pow factorial dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DividedVariablePowerFrobeniusCongrPow.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DividedVariablePowerFrobeniusCongrPow.lean#L10-L15

import Mathlib
import Definitions.hex_06.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffOfW
import Definitions.hex_29.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedVariablePowerFrobeniusCongrPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.CrysPrism GlobalTheory.CrysPrism.GoodX

theorem GlobalTheory.CrysPrism.GoodX.pow_factorial_dvd (i m : ℕ) : i.factorial ^ m ∣ (m * i).factorial := by sorry

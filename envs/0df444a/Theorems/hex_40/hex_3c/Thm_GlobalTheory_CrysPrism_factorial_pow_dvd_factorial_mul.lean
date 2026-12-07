-- Prove2me | Theorems.hex_40.hex_3c.Thm_GlobalTheory_CrysPrism_factorial_pow_dvd_factorial_mul
-- name    : GlobalTheory.CrysPrism.factorial_pow_dvd_factorial_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:21:26.670216+00:00
-- url     : https://prove2.me/theorems/403c7194-c814-5d59-8602-642d9c76e145
-- title:
--   Crys Prism: factorial pow dvd factorial mul
-- statement:
--   The Crys Prism construction uses the factorial pow dvd factorial mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DividedUniformizerPowerFrobeniusCongrPow.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DividedUniformizerPowerFrobeniusCongrPow.lean#L10-L15

import Mathlib
import Definitions.hex_06.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffOfW
import Definitions.hex_a4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedUniformizerPowerFrobeniusCongrPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysPrism

theorem GlobalTheory.CrysPrism.factorial_pow_dvd_factorial_mul (q k : ℕ) : q.factorial ^ k ∣ (k * q).factorial := by sorry

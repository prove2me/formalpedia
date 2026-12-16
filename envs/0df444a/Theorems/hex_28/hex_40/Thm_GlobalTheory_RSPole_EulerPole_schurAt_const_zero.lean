-- Prove2me | Theorems.hex_28.hex_40.Thm_GlobalTheory_RSPole_EulerPole_schurAt_const_zero
-- name    : GlobalTheory.RSPole.EulerPole.schurAt_const_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:10:47.302482+00:00
-- url     : https://prove2.me/theorems/28407617-730d-50bd-9a0c-56993c50d35f
-- title:
--   Euler Pole: schur At const zero
-- statement:
--   The Euler Pole construction uses the schur At const zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasProdLocalRankinSelbergFactorSelfOfEulerProduc.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasProdLocalRankinSelbergFactorSelfOfEulerProduc.lean#L12-L13

import Mathlib
import Definitions.hex_b7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurDir
import Definitions.hex_e8.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MultisetProdMapProductEqProdProd
import Definitions.hex_55.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasProdLocalRankinSelbergFactorSelfOfEulerProduc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.JSW
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.RSPole GlobalTheory.RSPole.EulerPole
open Filter Topology GlobalTheory.RSPole

theorem GlobalTheory.RSPole.EulerPole.schurAt_const_zero {n : ℕ} (a : Fin n → ℂ) : GlobalTheory.JSW.schurAt (fun _ => 0) a = 1 := by sorry

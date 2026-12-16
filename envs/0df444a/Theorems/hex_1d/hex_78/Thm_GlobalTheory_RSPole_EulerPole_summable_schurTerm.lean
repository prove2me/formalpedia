-- Prove2me | Theorems.hex_1d.hex_78.Thm_GlobalTheory_RSPole_EulerPole_summable_schurTerm
-- name    : GlobalTheory.RSPole.EulerPole.summable_schurTerm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:15:29.20958+00:00
-- url     : https://prove2.me/theorems/1d78c9f0-2214-5d9e-9836-c20f6a00f19b
-- title:
--   Euler Pole: summable schur Term
-- statement:
--   The Euler Pole construction uses the summable schur Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasProdLocalRankinSelbergFactorSelfOfEulerProduc.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasProdLocalRankinSelbergFactorSelfOfEulerProduc.lean#L58-L61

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

theorem GlobalTheory.RSPole.EulerPole.summable_schurTerm (q : ℕ) {n : ℕ} (a : Fin n → ℂ) (x : ℝ) (hfin : schurDir q a x ≠ ⊤) :
    Summable (schurTerm q a x) := by sorry

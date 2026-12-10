-- Prove2me | Theorems.hex_35.hex_37.Thm_GlobalTheory_Poinc_evalZ_eq_of_smul_eq_sum
-- name    : GlobalTheory.Poinc.evalZ_eq_of_smul_eq_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T12:53:26.10519+00:00
-- url     : https://prove2.me/theorems/353761da-6fc9-51ea-9d87-5200d0a5bdf5
-- title:
--   Poinc: eval Z eq of smul eq sum
-- statement:
--   The Poinc construction uses the eval Z eq of smul eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalZEqOfSmulEqSum.lean#L8-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalZEqOfSmulEqSum.lean#L8-L21

import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_62.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalZEqOfSmulEqSum
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
noncomputable section
open GlobalTheory GlobalTheory.Poinc

theorem GlobalTheory.Poinc.evalZ_eq_of_smul_eq_sum {X : Type} [AddCommGroup X] [Module.Finite ℤ X] {φ : InvFun ℤ} {m : ℕ}
    {γ : Fin m → LinearMap.BilinForm ℤ X} (h : φ.LinearOn γ) {b : LinearMap.BilinForm ℤ X} {k : ℕ} (hk : 0 < k)
    {cf : Fin m → ℕ} (he : k • b = ∑ j, cf j • γ j) : φ.evalZ b = ∑ j, ((cf j : ℝ) / k) * φ.evalZ (γ j) := by sorry

-- Prove2me | Theorems.hex_2c.hex_7c.Thm_GlobalTheory_CokerL_inv_mul_coeff_eq_of_X_pow_mul
-- name    : GlobalTheory.CokerL.inv_mul_coeff_eq_of_X_pow_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:41:05.890599+00:00
-- url     : https://prove2.me/theorems/2c7cedb8-fa4f-5380-b7f4-4f0107120732
-- title:
--   Coker L: inv mul coeff eq of X pow mul
-- statement:
--   The Coker L construction uses the inv mul coeff eq of X pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemPrimePowLatticeOfXPowSmulMem.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemPrimePowLatticeOfXPowSmulMem.lean#L9-L13

import Mathlib
import Definitions.hex_f2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiagScaleApply
import Definitions.hex_25.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPrimePowLatticeOfXPowSmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.CokerL
open Matrix

theorem GlobalTheory.CokerL.inv_mul_coeff_eq_of_X_pow_mul {K : Type} [Field K] {N : ℕ} {c : K} (hc : c ≠ 0)
    {f g : K⟦X⟧} (h : X ^ N * f = c • g) (k : ℕ) : c⁻¹ * coeff k f = coeff (k + N) g := by sorry

-- Prove2me | solution 1 for PI.MultFromLatWork.hs_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:28:06.093733+00:00
-- url     : https://prove2.me/submissions/a85c6895-6fa2-487c-ba79-9d48318fd1d4

import Mathlib
import Definitions.hex_39.hex_07.Def_Formalism_PeriodIntegrals_LatCountG
import Definitions.hex_4d.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeMultiplicity_EncardLeOfFinset
import Theorems.hex_af.hex_88.Thm_PI_MultFromLatWork_hs_eq_trace
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open Matrix
open scoped ENNReal
noncomputable section
open PI PI.MultFromLatWork
open Formalism.REAL
namespace PI.MultFromLatWork
theorem _root_.solution {n : ℕ} {k : Matrix (Fin n) (Fin n) ℂ} (hk1 : kᴴ * k = 1) (X : Matrix (Fin n) (Fin n) ℂ) :
    hs (k * X * kᴴ) = hs X := by
  rw [hs_eq_trace, hs_eq_trace]
  congr 1
  have e : (k * X * kᴴ)ᴴ * (k * X * kᴴ) = k * (Xᴴ * X) * kᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc kᴴ k, hk1, Matrix.one_mul]
  rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hk1, Matrix.one_mul]
end PI.MultFromLatWork

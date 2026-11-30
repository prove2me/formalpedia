-- Prove2me | solution 1 for GlobalTheory.RegSS.UComm.refl_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T07:09:47.495703+00:00
-- url     : https://prove2.me/submissions/a4059733-1694-4674-8dcd-6fcef0a27a09

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_32.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupCommutantScalars
import Theorems.hex_fb.hex_0a.Thm_GlobalTheory_RegSS_UComm_proj_mul_proj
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
noncomputable section
open Matrix Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open GlobalTheory GlobalTheory.RegSS GlobalTheory.RegSS.UComm
variable {A : Type} [Field A] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.RegSS.UComm
theorem _root_.solution (σ : A →+* A) (J : Matrix n n A) (v : n → A) (hv : hform σ J v v ≠ 0) :
    refl σ J v * refl σ J v = 1 := by
  set q := hform σ J v v
  have hP := proj_mul_proj σ J v
  have hc : -(2 / q) + -(2 / q) + -(2 / q) * -(2 / q) * q = 0 := by field_simp; ring
  simp only [refl, add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, hP, smul_smul]
  rw [add_assoc, ← add_assoc ((-(2 / q)) • proj σ J v), ← add_smul, ← add_smul, hc, zero_smul,
    add_zero]
end GlobalTheory.RegSS.UComm

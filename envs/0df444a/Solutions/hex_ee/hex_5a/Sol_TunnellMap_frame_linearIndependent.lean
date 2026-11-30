-- Prove2me | solution 1 for TunnellMap.frame_linearIndependent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:05:56.657524+00:00
-- url     : https://prove2.me/submissions/936727d5-b3ca-4f6b-8e5b-6b13d4bb171a

import Definitions.hex_33.hex_8f.Def_TunnellMap_OrthogonalFrameExistence
import Definitions.hex_be.hex_72.Def_TunnellMap_DeterministicFrame
import Theorems.hex_f2.hex_84.Thm_TunnellMap_linComb3_zero
import Theorems.hex_ca.hex_34.Thm_P2M_TunnellMap_orthogonalFrameExec_e__63bfe0839bbf
import Theorems.hex_47.hex_29.Thm_P2M_TunnellMap_orthogonalFrameExec_e__5f3ec14b19af
import Theorems.hex_44.hex_a9.Thm_TunnellMap_orthogonalFrameExec_z
import Theorems.hex_5a.hex_e8.Thm_TunnellMap_OrthogonalFrame_linComb3_injective
import Theorems.hex_24.hex_df.Thm_TunnellMap_dot_tau
import Theorems.hex_9a.hex_89.Thm_TunnellMap_evenEquiv_apply
import Theorems.hex_ba.hex_cc.Thm_TunnellMap_evenEquiv_symm_apply
import Theorems.hex_10.hex_07.Thm_TunnellMap_qForm_aLift
import Theorems.hex_4a.hex_52.Thm_TunnellMap_qForm_bLift
import Theorems.hex_52.hex_0c.Thm_TunnellMap_qForm_tau
attribute [local simp] TunnellMap.dot_tau
attribute [local simp] TunnellMap.evenEquiv_apply
attribute [local simp] TunnellMap.evenEquiv_symm_apply
attribute [local simp] TunnellMap.qForm_aLift
attribute [local simp] TunnellMap.qForm_bLift
attribute [local simp] TunnellMap.qForm_tau


attribute [local simp] TunnellMap.orthogonalFrameExec_e₁
attribute [local simp] TunnellMap.orthogonalFrameExec_e₂
attribute [local simp] TunnellMap.orthogonalFrameExec_z

set_option autoImplicit true
open TunnellMap
variable {p : Triple} (F : OrthogonalFrame p)
namespace TunnellMap
theorem _root_.solution {a b : ℤ}
    (h : span2 a b F.e₁ F.e₂ = ⟨0, 0, 0⟩) : a = 0 ∧ b = 0 := by
  have h0 : span2 (0 : ℤ) 0 F.e₁ F.e₂ = ⟨0, 0, 0⟩ := by
    apply Triple.ext <;> simp
  have hlin : linComb3 a b 0 F.e₁ F.e₂ F.z = linComb3 0 0 0 F.e₁ F.e₂ F.z := by
    rw [linComb3_zero, linComb3_zero, h, h0]
  have key : ((a, b, 0) : ℤ × ℤ × ℤ) = (0, 0, 0) := F.linComb3_injective (by exact hlin)
  exact ⟨congrArg (fun t : ℤ × ℤ × ℤ => t.1) key,
    congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) key⟩
end TunnellMap

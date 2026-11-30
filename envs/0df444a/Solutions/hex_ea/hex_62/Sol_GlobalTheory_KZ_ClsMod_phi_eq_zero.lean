-- Prove2me | solution 1 for GlobalTheory.KZ.ClsMod.phi_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:58:27.649853+00:00
-- url     : https://prove2.me/submissions/8f452149-660e-4c5e-821c-73f677e605f1

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowProperties
import Theorems.hex_35.hex_c5.Thm_GlobalTheory_KZ_ClsMod_idl_pow_eq_ker
import Theorems.hex_c9.hex_27.Thm_GlobalTheory_KZ_ClsMod_phi_tmul
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ClsMod
variable {l : ℕ} [Fact l.Prime] {G : Type} [AddCommGroup G]
namespace GlobalTheory.KZ.ClsMod
theorem _root_.solution (n : ℕ) (x : ℤ_[l] ⊗[ℤ] G) (hx : x ∈ (idl l) ^ n • (⊤ : Submodule ℤ_[l] (ℤ_[l] ⊗[ℤ] G))) :
    phi n x = 0 := by
  refine Submodule.smul_induction_on hx (fun a ha m hm => ?_) (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
  clear hm
  rw [idl_pow_eq_ker, RingHom.mem_ker] at ha
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul c g =>
    rw [TensorProduct.smul_tmul', phi_tmul, smul_eq_mul]
    simp [psi, ha]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, add_zero]
end GlobalTheory.KZ.ClsMod

-- Prove2me | solution 1 for GlobalTheory.KZ.ClsMod.exists_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:14:32.981176+00:00
-- url     : https://prove2.me/submissions/13d93b72-1005-46e0-8bdf-97fca738594d

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowProperties
import Theorems.hex_12.hex_13.Thm_GlobalTheory_KZ_ClsMod_mk_tmul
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
theorem _root_.solution (n : ℕ) (y : Q l n G) : ∃ g : G, Submodule.Quotient.mk ((1 : ℤ_[l]) ⊗ₜ[ℤ] g) = y := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  induction m using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul c g => exact ⟨_, (mk_tmul n c g).symm⟩
  | add x y hx hy =>
    obtain ⟨gx, hx⟩ := hx
    obtain ⟨gy, hy⟩ := hy
    exact ⟨gx + gy, by rw [TensorProduct.tmul_add, Submodule.Quotient.mk_add, hx, hy, Submodule.Quotient.mk_add]⟩
end GlobalTheory.KZ.ClsMod

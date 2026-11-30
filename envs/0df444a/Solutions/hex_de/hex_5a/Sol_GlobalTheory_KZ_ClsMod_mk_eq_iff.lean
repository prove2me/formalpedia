-- Prove2me | solution 1 for GlobalTheory.KZ.ClsMod.mk_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:10:13.105433+00:00
-- url     : https://prove2.me/submissions/e9692baf-43b9-43ae-995f-f6e4d63bb708

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowProperties
import Theorems.hex_24.hex_61.Thm_GlobalTheory_KZ_ClsMod_smul_mem_of_toZModPow
import Theorems.hex_23.hex_5d.Thm_GlobalTheory_KZ_ClsMod_psi_one
import Theorems.hex_c9.hex_27.Thm_GlobalTheory_KZ_ClsMod_phi_tmul
import Theorems.hex_ea.hex_62.Thm_GlobalTheory_KZ_ClsMod_phi_eq_zero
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
theorem _root_.solution (n : ℕ) (g g' : G) :
    (Submodule.Quotient.mk ((1 : ℤ_[l]) ⊗ₜ[ℤ] g) : Q l n G) = Submodule.Quotient.mk ((1 : ℤ_[l]) ⊗ₜ[ℤ] g') ↔
      ∃ h : G, g = g' + (l ^ n) • h := by
  constructor
  · intro e
    rw [Submodule.Quotient.eq, ← TensorProduct.tmul_sub] at e
    have h0 := phi_eq_zero n _ e
    rw [phi_tmul, psi_one, QuotientAddGroup.eq_zero_iff] at h0
    obtain ⟨h, hh⟩ := h0
    refine ⟨h, ?_⟩
    simp only [nsmulAddMonoidHom_apply] at hh
    rw [hh]; abel
  · rintro ⟨h, rfl⟩
    rw [Submodule.Quotient.eq, ← TensorProduct.tmul_sub, add_sub_cancel_left, TensorProduct.tmul_smul,
      ← Nat.cast_smul_eq_nsmul ℤ_[l]]
    apply smul_mem_of_toZModPow
    rw [map_natCast, ZMod.natCast_self]
end GlobalTheory.KZ.ClsMod

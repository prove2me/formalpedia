-- Prove2me | solution 1 for GlobalTheory.DetShiftWeyl.detPow_mul_mem_delW_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:54:01.807236+00:00
-- url     : https://prove2.me/submissions/fb12be52-c4dc-4798-8a31-b8a8c55720c4

import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
import Definitions.hex_5a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetPowerProductMulMemDelWShiftIff
import Theorems.hex_cb.hex_29.Thm_GlobalTheory_DetShiftWeyl_delW_le_comap
import Theorems.hex_53.hex_aa.Thm_GlobalTheory_DetShiftWeyl_delW_shift_le_map
import Theorems.hex_9b.hex_c1.Thm_GlobalTheory_DetShiftWeyl_polFun_detPoly
import Theorems.hex_ec.hex_d0.Thm_GlobalTheory_DetShiftWeyl_detPoly_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DetShiftWeyl
open MvPolynomial WeylLatticeDuality GlobalTheory.IntegralityCompare
namespace GlobalTheory.DetShiftWeyl
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (T : Type) [Fintype T] (N : ℕ) (ν : T → Fin N → ℕ)
    (k : T → ℕ) (Φ : MvPolynomial (T × Fin N × Fin N) ℂ_[p]),
    ((fun y => (∏ τ, (y τ).det ^ k τ) * polFun Φ y) ∈ WeylLatticeDuality.DelW p T N (fun τ r => ν τ r + k τ) ↔
      polFun Φ ∈ WeylLatticeDuality.DelW p T N ν) := by
  intro p _ T _ N ν k Φ
  constructor
  · intro h
    obtain ⟨G, hGm, hGe⟩ := AddSubgroup.mem_map.mp (delW_shift_le_map p T N ν k h)
    obtain ⟨hG, hR⟩ := AddSubgroup.mem_inf.mp hGm
    obtain ⟨Ψ, rfl⟩ := AddMonoidHom.mem_range.mp hR
    haveI : Infinite ℂ_[p] := CharZero.infinite _
    have hpoly : detPoly ℂ_[p] N k * Ψ = detPoly ℂ_[p] N k * Φ := by
      apply MvPolynomial.funext
      intro x
      let y : T → Matrix (Fin N) (Fin N) ℂ_[p] := fun τ a b => x (τ, a, b)
      have hy : (∏ τ, (y τ).det ^ k τ) * polFun Ψ y = (∏ τ, (y τ).det ^ k τ) * polFun Φ y := congrFun hGe y
      have h1 := polFun_detPoly ℂ_[p] N k y
      have hm : ∀ A B : MvPolynomial (T × Fin N × Fin N) ℂ_[p], polFun (A * B) y = polFun A y * polFun B y :=
        fun A B => by simp [polFun]
      show polFun (detPoly ℂ_[p] N k * Ψ) y = polFun (detPoly ℂ_[p] N k * Φ) y
      rw [hm, hm, h1, hy]
    have hΨ : Ψ = Φ := mul_left_cancel₀ (detPoly_ne_zero ℂ_[p] N k) hpoly
    subst hΨ
    exact hG
  · intro h
    exact AddSubgroup.mem_comap.mp (delW_le_comap p T N ν k h)
end GlobalTheory.DetShiftWeyl

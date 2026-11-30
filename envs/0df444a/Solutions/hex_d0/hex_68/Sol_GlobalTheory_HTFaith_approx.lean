-- Prove2me | solution 1 for GlobalTheory.HTFaith.approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:38:52.682674+00:00
-- url     : https://prove2.me/submissions/71036548-45c1-494d-a0ea-d452ac847672

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_cb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderFaithfulLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open scoped TensorProduct
open GlobalTheory GlobalTheory.HTFaith
namespace GlobalTheory.HTFaith
theorem _root_.solution (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] (w : M ⊗[ℤ] ℤ_[p]) :
    ∃ a : M, ∃ z : M ⊗[ℤ] ℤ_[p], w = a ⊗ₜ 1 + (p : ℤ) • z := by
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul a s =>
    obtain ⟨t, ht⟩ : ∃ t : ℤ_[p], s - (PadicInt.appr s 1 : ℤ_[p]) = (p : ℤ_[p]) * t := by
      have := PadicInt.appr_spec 1 s
      rw [pow_one, Ideal.mem_span_singleton] at this
      obtain ⟨t, ht⟩ := this
      exact ⟨t, ht⟩
    refine ⟨(PadicInt.appr s 1 : ℤ) • a, a ⊗ₜ t, ?_⟩
    have hs : s = (PadicInt.appr s 1 : ℤ) • (1 : ℤ_[p]) + (p : ℤ) • t := by
      rw [zsmul_eq_mul, zsmul_eq_mul, _root_.mul_one]; push_cast; rw [← ht]; ring
    conv_lhs => rw [hs]
    rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | add w1 w2 h1 h2 =>
    obtain ⟨a1, z1, rfl⟩ := h1
    obtain ⟨a2, z2, rfl⟩ := h2
    exact ⟨a1 + a2, z1 + z2, by rw [TensorProduct.add_tmul, smul_add]; abel⟩
end GlobalTheory.HTFaith

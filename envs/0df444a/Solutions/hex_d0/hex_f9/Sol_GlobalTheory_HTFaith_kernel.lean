-- Prove2me | solution 1 for GlobalTheory.HTFaith.kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:39:00.566501+00:00
-- url     : https://prove2.me/submissions/0adbd6a2-c8dd-4aa7-b760-3fef24692819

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
theorem _root_.solution (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module.Free ℤ M] (x : M)
    (z : M ⊗[ℤ] ℤ_[p]) (h : x ⊗ₜ 1 = (p : ℤ) • z) : ∃ u : M, x = (p : ℤ) • u := by
  classical
  let b := Module.Free.chooseBasis ℤ M
  have hd : ∀ i, (p : ℤ) ∣ b.repr x i := by
    intro i
    let f : M ⊗[ℤ] ℤ_[p] →ₗ[ℤ] ℤ_[p] :=
      (TensorProduct.lid ℤ ℤ_[p]).toLinearMap ∘ₗ TensorProduct.map (b.coord i) LinearMap.id
    have h1 : f (x ⊗ₜ 1) = f ((p : ℤ) • z) := by rw [h]
    have h0 : f (x ⊗ₜ 1) = ((b.repr x i : ℤ) : ℤ_[p]) := by
      show (TensorProduct.lid ℤ ℤ_[p]) (TensorProduct.map (b.coord i) LinearMap.id (x ⊗ₜ[ℤ] (1 : ℤ_[p]))) = _
      rw [TensorProduct.map_tmul, TensorProduct.lid_tmul, LinearMap.id_apply, Module.Basis.coord_apply,
        zsmul_eq_mul, _root_.mul_one]
    rw [map_zsmul, h0, zsmul_eq_mul] at h1
    have h3 : ‖((b.repr x i : ℤ) : ℤ_[p])‖ < 1 := by
      rw [h1]; push_cast
      rw [norm_mul, PadicInt.norm_p]
      have := PadicInt.norm_le_one (f z)
      have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
      calc (p:ℝ)⁻¹ * ‖f z‖ ≤ (p:ℝ)⁻¹ * 1 := by gcongr
        _ < 1 := by rw [_root_.mul_one]; exact inv_lt_one_of_one_lt₀ hp
    exact (PadicInt.norm_int_lt_one_iff_dvd _).1 h3
  choose c hc using hd
  refine ⟨∑ i ∈ (b.repr x).support, c i • b i, ?_⟩
  conv_lhs => rw [← b.linearCombination_repr x]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hc i, smul_smul]
end GlobalTheory.HTFaith

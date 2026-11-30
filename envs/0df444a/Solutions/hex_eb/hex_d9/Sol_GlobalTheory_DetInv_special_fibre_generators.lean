-- Prove2me | solution 1 for GlobalTheory.DetInv.special_fibre_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:46:17.53298+00:00
-- url     : https://prove2.me/submissions/b4348551-bfbf-4044-946e-a940c0b48685

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_f0.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformizerSeparableReductionStatement
import Definitions.hex_fd.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionUniformizerNilpotentStatement
import Definitions.hex_ca.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CyclicGeneratorsInvariantTopStatement
import Definitions.hex_a6.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRepReductionStructure
import Theorems.hex_95.hex_c7.Thm_GlobalTheory_T_cyclic_generators_invariant_top
import Theorems.hex_37.hex_d1.Thm_GlobalTheory_T_exists_uniformizer_separable_reduction
import Theorems.hex_bb.hex_7e.Thm_GlobalTheory_T_reduction_uniformizer_nilpotent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv
namespace GlobalTheory.DetInv
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Free ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (h d N : ℕ) (b : Module.Basis (Fin d) ℤ_[p] Λ) (s : ℤ_[p] →+* WittVector p k) (ρ : Λ →+* Matrix (Fin h) (Fin h) (WittVector p k)), (∀ c : ℤ_[p], ρ (algebraMap ℤ_[p] Λ c) = s c • (1 : Matrix (Fin h) (Fin h) (WittVector p k))) → (∀ a : Λ, (ρ a).charpoly = ((LinearMap.mulLeft ℤ_[p] a).charpoly ^ N).map s) → ∃ x : Fin N → Fin h → k, Submodule.span k (Set.range fun ij : Fin N × Fin d => (ρ (b ij.2)).map WittVector.constantCoeff *ᵥ x ij.1) = ⊤ := by
  intro p _ Λ _ _ _ _ _ _ k _ _ _ h d N b s ρ hρ hch
  obtain ⟨e, π, a, u, h0, he, hp, hmon, hmem, -, hψ⟩ := GlobalTheory.T.exists_uniformizer_separable_reduction p Λ
  let c : WittVector p k →+* k := WittVector.constantCoeff
  let ψ : ℤ_[p] →+* k := c.comp s
  let Φ : Λ →+* Matrix (Fin h) (Fin h) k := c.mapMatrix.comp ρ
  have hΦ : ∀ l, Φ l = (ρ l).map c := fun l => rfl
  obtain ⟨hsep, hcp⟩ := hψ k ψ
  have hsurj : Function.Surjective c := fun r =>
    ⟨WittVector.teichmuller p r, by
      simp only [c, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]⟩
  have hker : ∀ w, c w = 0 → (p : WittVector p k) ∣ w := fun w hw =>
    Ideal.mem_span_singleton.1 ((WittVector.mem_span_p_iff_coeff_zero_eq_zero w).2 hw)
  have hcp0 : c p = 0 := by rw [map_natCast, CharP.cast_eq_zero]
  obtain ⟨ht0, htk⟩ := GlobalTheory.T.reduction_uniformizer_nilpotent p (WittVector p k) k Λ h e c ρ π u
    (WittVector.p_nonzero p k) hsurj hker hcp0 he hp
  have hscal : Φ.comp (algebraMap ℤ_[p] Λ) = (algebraMap k (Matrix (Fin h) (Fin h) k)).comp ψ := by
    refine RingHom.ext fun z => ?_
    change Φ (algebraMap ℤ_[p] Λ z) = algebraMap k (Matrix (Fin h) (Fin h) k) (ψ z)
    rw [hΦ, hρ, Algebra.algebraMap_eq_smul_one]
    ext i j
    by_cases hij : i = j <;> simp [ψ, hij, Matrix.one_apply]
  have hscal' : ∀ z (l : Λ), Φ (z • l) = ψ z • Φ l := by
    intro z l
    have : Φ (algebraMap ℤ_[p] Λ z) = algebraMap k (Matrix (Fin h) (Fin h) k) (ψ z) :=
      RingHom.congr_fun hscal z
    rw [Algebra.smul_def, map_mul, this, ← Algebra.smul_def]
  have haev : Polynomial.aeval (Φ a) (h0.map ψ) = Φ (Polynomial.aeval a h0) := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map,
      hscal]
  obtain ⟨m, hm⟩ := Ideal.mem_span_singleton.1 hmem
  have hT : (Φ a).charpoly = (h0.map ψ) ^ (e * N) := by
    rw [hΦ, Matrix.charpoly_map, hch, Polynomial.map_map, Polynomial.map_pow, pow_mul, ← hcp]
  obtain ⟨x, hx⟩ := GlobalTheory.T.cyclic_generators_invariant_top k h e N (Φ π) (Φ a) (h0.map ψ) he (hmon.map ψ) hsep
    (by rw [← map_mul, ← map_mul, mul_comm]) ht0 htk
    (fun x => ⟨Φ m *ᵥ x, by rw [haev, hm, map_mul, Matrix.mulVec_mulVec]⟩) hT
  refine ⟨x, ?_⟩
  set U := Submodule.span k (Set.range fun ij : Fin N × Fin d =>
    (ρ (b ij.2)).map WittVector.constantCoeff *ᵥ x ij.1) with hU
  have key : ∀ (l : Λ) i, Φ l *ᵥ x i ∈ U := by
    intro l i
    rw [← b.sum_repr l, map_sum, Matrix.sum_mulVec]
    refine U.sum_mem fun j _ => ?_
    rw [hscal', Matrix.smul_mulVec]
    exact U.smul_mem _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  have stab : ∀ (l : Λ), ∀ z ∈ U, Φ l *ᵥ z ∈ U := by
    intro l z hz
    have : U ≤ U.comap (Φ l).mulVecLin := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨i, j⟩, rfl⟩
      change Φ l *ᵥ (Φ (b j) *ᵥ x i) ∈ U
      rw [Matrix.mulVec_mulVec, ← map_mul]
      exact key _ _
    exact this hz
  refine hx U (fun i => ?_) (stab π) (stab a)
  simpa using key 1 i
end GlobalTheory.DetInv

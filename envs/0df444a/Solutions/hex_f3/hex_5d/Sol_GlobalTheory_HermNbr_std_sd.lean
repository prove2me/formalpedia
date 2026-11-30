-- Prove2me | solution 1 for GlobalTheory.HermNbr.std_sd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:37:53.19013+00:00
-- url     : https://prove2.me/submissions/f05754f1-092a-446c-b6ac-fa4c4edae224

import Mathlib
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitMulMemIff
import Definitions.hex_ff.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StdPowMemOfLe
import Theorems.hex_91.hex_8d.Thm_GlobalTheory_HermNbr_mem_std
import Theorems.hex_0d.hex_05.Thm_GlobalTheory_HermNbr_conj_mem_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.HermNbr
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] {r : ℕ}
namespace GlobalTheory.HermNbr
theorem _root_.solution (c : O ≃+* O) (cK : K ≃+* K)
    (hcK : ∀ x, cK (algebraMap O K x) = algebraMap O K (c x)) (hc2 : ∀ x, cK (cK x) = x)
    (J : Matrix (Fin r) (Fin r) O) (hJ : IsUnit J.det) :
    IsSD cK (J.map (algebraMap O K)) (Submodule.span O (Set.range (Pi.basisFun K (Fin r)))) := by
  classical
  intro x
  constructor
  · intro hx y hy
    rw [mem_std] at hx hy
    unfold hf
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply]
    refine Subring.sum_mem _ fun i _ => mul_mem (conj_mem_range c cK hcK (hx i)) ?_
    exact Subring.sum_mem _ fun j _ => mul_mem ⟨_, rfl⟩ (hy j)
  · intro h
    rw [mem_std]
    set w : Fin r → K := Matrix.vecMul (fun i => cK (x i)) (J.map (algebraMap O K)) with hw
    have hwR : ∀ j, w j ∈ (algebraMap O K).range := by
      intro j
      have hej : Pi.single j (1 : K) ∈ Submodule.span O (Set.range (Pi.basisFun K (Fin r))) :=
        Submodule.subset_span ⟨j, Pi.basisFun_apply K (Fin r) j⟩
      have := h _ hej
      unfold hf at this
      rwa [Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at this
    have hJJ : J.map (algebraMap O K) * J⁻¹.map (algebraMap O K) = 1 := by
      rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hJ, Matrix.map_one _ (map_zero _) (map_one _)]
    have hx' : (fun i => cK (x i)) = Matrix.vecMul w (J⁻¹.map (algebraMap O K)) := by
      rw [hw, Matrix.vecMul_vecMul, hJJ, Matrix.vecMul_one]
    intro i
    have hi : cK (x i) ∈ (algebraMap O K).range := by
      rw [show cK (x i) = (fun i => cK (x i)) i from rfl, hx']
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
      exact Subring.sum_mem _ fun j _ => mul_mem (hwR j) ⟨_, rfl⟩
    rw [← hc2 (x i)]
    exact conj_mem_range c cK hcK hi
end GlobalTheory.HermNbr

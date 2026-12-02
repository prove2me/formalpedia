-- Prove2me | solution 1 for OffloadGNEP.Mono.jacobian_psd_of_Bs_psd
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:11:01.567853+00:00
-- url     : https://prove2.me/submissions/c2aa7204-f418-4475-9c93-7d2543665daf

import Mathlib
import Definitions.hex_ab.hex_e8.Def_OffloadGNEP_Mono_Setting

set_option autoImplicit false

open OffloadGNEP.Mono
open scoped Matrix

private theorem offload_sumTier (f : Tier → ℝ) :
    (∑ i, f i) = f .m + f .clet + f .cloud := by
  change (∑ i ∈ ({Tier.m, Tier.clet, Tier.cloud} : Finset Tier), f i) = _
  simp [add_assoc]

theorem solution {N : ℕ} (P : Params N) (hA : P.AssumptionA) (hS : P.Standing)
    (x : Fin N → Tier → ℝ) (hx : x ∈ K P) (hB : (Bs P x).PosSemidef) :
    ∀ h : Fin N × Tier → ℝ, 0 ≤ ∑ p, h p * Matrix.mulVec (JF P x) h p := by
  classical
  intro h
  have hAu : ∀ u, 0 ≤ Au P x u := by
    intro u
    have hxsum : x u .m + x u .clet + x u .cloud = 1 := (hx.1 u).2.1
    have hxc : 0 ≤ x u .clet := (hx.1 u).1 .clet
    have hxcl : 0 ≤ x u .cloud := (hx.1 u).1 .cloud
    have hxm : x u .m ≤ 1 := by linarith
    have hα : 0 ≤ P.alpha u := le_of_lt (hA.2.2 u).1
    have hαlt : P.alpha u < 1 := (hA.2.2 u).2.1
    have hden : 0 ≤ 1 - P.alpha u * x u .m := by
      have hm := mul_le_mul_of_nonneg_left hxm hα
      nlinarith
    unfold Au
    exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg hden 3)
  let hc : Fin N → ℝ := fun u => h (u, Tier.clet)
  have hquad : dotProduct hc (Matrix.mulVec (Bs P x) hc) =
      dotProduct hc (Matrix.mulVec (Bmat P x) hc) := by
    rw [Bs, Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec,
      dotProduct_add, Matrix.dotProduct_transpose_mulVec]
    simp only [smul_eq_mul]
    ring
  have hBq : 0 ≤ dotProduct hc (Matrix.mulVec (Bmat P x) hc) := by
    rw [← hquad]
    simpa using hB.dotProduct_mulVec_nonneg hc
  have hrowm (u : Fin N) :
      Matrix.mulVec (JF P x) h (u, Tier.m) = Au P x u * h (u, Tier.m) := by
    simp [JF, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, offload_sumTier, ite_mul]
  have hrowc (u : Fin N) :
      Matrix.mulVec (JF P x) h (u, Tier.clet) = Matrix.mulVec (Bmat P x) hc u := by
    simp [JF, Bmat, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, offload_sumTier, hc]
  have hrowcl (u : Fin N) : Matrix.mulVec (JF P x) h (u, Tier.cloud) = 0 := by
    simp [JF, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, offload_sumTier, ite_mul]
  have hsplit : (∑ p, h p * Matrix.mulVec (JF P x) h p) =
      (∑ u, Au P x u * h (u, Tier.m) ^ 2) +
      dotProduct hc (Matrix.mulVec (Bmat P x) hc) := by
    rw [Fintype.sum_prod_type]
    simp only [offload_sumTier, hrowm, hrowc, hrowcl, mul_zero, add_zero]
    rw [Finset.sum_add_distrib]
    unfold dotProduct hc
    congr 1
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [hsplit]
  exact add_nonneg (Finset.sum_nonneg fun u _ => mul_nonneg (hAu u) (sq_nonneg _)) hBq

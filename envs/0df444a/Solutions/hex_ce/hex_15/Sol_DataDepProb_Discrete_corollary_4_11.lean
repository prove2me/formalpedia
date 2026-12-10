-- Prove2me | solution 1 for DataDepProb.Discrete.corollary_4_11
-- status  : ACCEPTED   (prove)
-- author  : @sakusakushiitake
-- created : 2026-12-10T12:40:39.874529+00:00
-- url     : https://prove2.me/submissions/5d0f5655-e542-4c1c-bc36-12f90e24052d

import Mathlib
import Definitions.hex_a9.hex_81.Def_DataDepProb_Discrete_Simplex
import Definitions.hex_1c.hex_67.Def_DataDepProb_Discrete_Divergence

/- Feldman, Kale, Majid and Talwar, Corollary 4.11. The exact inequality
   follows from the approximate one by the first-order condition on C. -/
open DataDepProb.Discrete Real Filter Topology
set_option maxHeartbeats 1000000

private lemma compact_prob {d : ℕ} {C : Set (Fin d → ℝ)} (hc : IsClosed C)
    (hs : C ⊆ simplex d) : IsCompact C := by
  apply (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := 1)).of_isClosed_subset hc
  intro r hr
  refine ⟨(hs hr).1, fun i => ?_⟩
  change r i ≤ 1
  rw [← (hs hr).2]
  exact Finset.single_le_sum (fun j _ => (hs hr).1 j) (Finset.mem_univ i)

private lemma supporting {d : ℕ} {U : Set (Fin d → ℝ)} {P : (Fin d → ℝ) → ℝ}
    (hc : ConvexOn ℝ U P) {v w : Fin d → ℝ} (hv : v ∈ U) (hw : w ∈ U)
    (hd : DifferentiableAt ℝ P v) :
    fderiv ℝ P v (w - v) ≤ P w - P v := by
  have lim := (hd.hasFDerivAt.hasLineDerivAt (w-v)).tendsto_slope_zero_right
  apply le_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
  have h0 : 0 < t := ht
  have h1 : t < 1 := ht'
  rw [smul_eq_mul,inv_mul_le_iff₀ h0,
    show v + t • (w-v) = (1-t) • v + t • w by module]
  have h := hc.2 hv hw (sub_nonneg.mpr h1.le) h0.le (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at h
  linarith only [h]


private lemma kl_derivative {d : ℕ} (v z : Fin d → ℝ) (hv : ∀ i, 0 < v i)
    (hz : ∀ i, 0 < z i) :
    HasFDerivAt (fun r => kl r z)
      (∑ i, (log (v i / z i) + 1) •
        (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)) v := by
  unfold kl
  apply HasFDerivAt.fun_sum
  intro i _
  have h := hasFDerivAt_apply (𝕜 := ℝ) i v
  have hv0 := (hv i).ne'
  have hz0 := (hz i).ne'
  have h' := h.mul ((h.mul_const (z i)⁻¹).log (mul_ne_zero hv0 (inv_ne_zero hz0)))
  simp only [div_eq_mul_inv]
  convert h' using 1 <;> try rfl
  ext y
  simp [smul_eq_mul]
  field_simp
  ring

private lemma kl_identity {d : ℕ} (v w z : Fin d → ℝ)
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) (hz : ∀ i, 0 < z i)
    (hvs : v ∈ simplex d) (hws : w ∈ simplex d) :
    fderiv ℝ (fun r => kl r z) v (w-v) = kl w z - kl w v - kl v z := by
  rw [(kl_derivative v z hv hz).fderiv, sum_apply]
  have hzero : ∑ i, (w i - v i) = 0 := by rw [Finset.sum_sub_distrib,hws.2,hvs.2,sub_self]
  unfold kl
  rw [← add_zero ((∑ i, w i * log (w i / z i)) - _ - _), ← hzero,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_apply, ContinuousLinearMap.proj_apply, Pi.sub_apply,
    smul_eq_mul, log_div (hv i).ne' (hz i).ne', log_div (hw i).ne' (hz i).ne',
    log_div (hw i).ne' (hv i).ne']
  ring
theorem solution {d : ℕ} (C : Set (Fin d → ℝ)) (hCsub : C ⊆ simplex d)
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hCcv : Convex ℝ C) (hCpos : ∀ r ∈ C, ∀ x, 0 < r x)
    (z : Fin d → ℝ) (hz : z ∈ simplex d) (hzpos : ∀ x, 0 < z x)
    (P : (Fin d → ℝ) → ℝ) (U : Set (Fin d → ℝ)) (hU : IsOpen U) (hCU : C ⊆ U)
    (hPd : ContDiffOn ℝ 1 P U) (hPc : ConvexOn ℝ U P) (lam : ℝ) (hlam : 0 ≤ lam) :
    (∃ v ∈ C, IsMinOn (fun r => kl r z + lam * P r) C v) ∧
    (∀ v ∈ C, IsMinOn (fun r => kl r z + lam * P r) C v →
      ∀ w ∈ C, kl w v + kl v z + lam * P v ≤ kl w z + lam * P w) ∧
    ∀ τ : ℝ, 0 ≤ τ → ∀ v ∈ C,
      (∀ w ∈ C, fderiv ℝ (fun r => kl r z + lam * P r) v (v - w) ≤ τ) →
      ∀ w ∈ C, kl w v + kl v z + lam * P v ≤ kl w z + lam * P w + τ := by
  let J := fun r => kl r z + lam * P r
  have dp (v) (hv : v ∈ C) : DifferentiableAt ℝ P v :=
    (hPd.differentiableOn one_ne_zero v (hCU hv)).differentiableAt (hU.mem_nhds (hCU hv))
  have dk (v) (hv : v ∈ C) : DifferentiableAt ℝ (fun r => kl r z) v :=
    (kl_derivative v z (hCpos v hv) hzpos).differentiableAt
  have dj (v) (hv : v ∈ C) : DifferentiableAt ℝ J v :=
    (dk v hv).add ((dp v hv).const_mul lam)
  have approx (τ : ℝ) (v) (hv : v ∈ C)
      (bound : ∀ w ∈ C, fderiv ℝ J v (v-w) ≤ τ) (w) (hw : w ∈ C) :
      kl w v + kl v z + lam * P v ≤ kl w z + lam * P w + τ := by
    have h := bound w hw
    rw [← neg_sub w v,map_neg] at h
    have der := ((dk v hv).hasFDerivAt.add ((dp v hv).hasFDerivAt.const_mul lam)).fderiv
    change -(fderiv ℝ ((fun r => kl r z) + fun y => lam * P y) v) (w-v) ≤ τ at h
    rw [der,ContinuousLinearMap.add_apply,smul_apply,smul_eq_mul,
      kl_identity v w z (hCpos v hv) (hCpos w hw) hzpos (hCsub hv) (hCsub hw)] at h
    have hp := supporting hPc (hCU hv) (hCU hw) (dp v hv)
    linarith only [h,mul_le_mul_of_nonneg_left hp hlam]
  refine ⟨(compact_prob hCcl hCsub).exists_isMinOn hCne
    (fun v hv => (dj v hv).continuousAt.continuousWithinAt),?_,fun τ _ => approx τ⟩
  intro v hv hmin w hw
  have hl : IsLocalMinOn J C v := hmin.localize
  have bound (y) (hy : y ∈ C) : fderiv ℝ J v (v-y) ≤ 0 := by
    rw [← neg_sub y v,map_neg,neg_nonpos]
    exact hl.hasFDerivWithinAt_nonneg (dj v hv).hasFDerivAt.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset (hCcv.segment_subset hv hy))
  simpa using approx 0 v hv bound w hw



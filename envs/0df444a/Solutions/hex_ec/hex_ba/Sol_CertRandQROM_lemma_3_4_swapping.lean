-- Prove2me | solution 1 for CertRandQROM.lemma_3_4_swapping
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:12:52.893164+00:00
-- url     : https://prove2.me/submissions/fbaab852-ec46-47e2-a58f-779edc94aac1

import Mathlib
import Definitions.hex_af.hex_3a.Def_CertRandQROM_queryNorm

open CertRandQROM

section helpers
variable {U W : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]

private lemma phase_apply' (h : U → Bool) (ψ : EuclideanSpace ℂ (U × W)) (p : U × W) :
    phaseOracle h ψ p = (if h p.1 then -1 else 1) * ψ p := rfl

private lemma phase_sub' (h : U → Bool) (ψ φ : EuclideanSpace ℂ (U × W)) :
    phaseOracle h ψ - phaseOracle h φ = phaseOracle h (ψ - φ) := by
  ext p
  simp only [PiLp.sub_apply, phase_apply']
  ring

private lemma norm_phase' (h : U → Bool) (ψ : EuclideanSpace ℂ (U × W)) :
    ‖phaseOracle h ψ‖ = ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [phase_apply', norm_mul]
  split_ifs <;> simp

private lemma sqrt_sum_le_sum_sqrt' {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.sqrt (f i) := by
  calc Real.sqrt (∑ i ∈ s, f i) = Real.sqrt (∑ i ∈ s, (Real.sqrt (f i)) ^ 2) := by
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        rw [Real.sq_sqrt (hf i hi)]
    _ ≤ Real.sqrt ((∑ i ∈ s, Real.sqrt (f i)) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => Real.sqrt_nonneg _))
    _ = ∑ i ∈ s, Real.sqrt (f i) :=
        Real.sqrt_sq (Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _))

private lemma norm_phase_diff' (h h' : U → Bool) (ψ : EuclideanSpace ℂ (U × W)) :
    ‖phaseOracle h ψ - phaseOracle h' ψ‖ ≤
      2 * ∑ u ∈ Finset.univ.filter (fun u => h u ≠ h' u),
        Real.sqrt (∑ a : W, ‖ψ (u, a)‖ ^ 2) := by
  set D := Finset.univ.filter (fun u => h u ≠ h' u) with hD
  have hsq : ‖phaseOracle h ψ - phaseOracle h' ψ‖ ^ 2 =
      4 * ∑ u ∈ D, ∑ a : W, ‖ψ (u, a)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => h u ≠ h' u)]
    have h0 : ∑ u ∈ Finset.univ.filter (fun u => ¬ (h u ≠ h' u)),
        ∑ a : W, ‖(phaseOracle h ψ - phaseOracle h' ψ) (u, a)‖ ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu
      apply Finset.sum_eq_zero
      intro a _
      simp [phase_apply', hu]
    rw [h0, add_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have e : (phaseOracle h ψ - phaseOracle h' ψ) (u, a) =
        ((if h u then -1 else 1) - (if h' u then -1 else 1)) * ψ (u, a) := by
      simp only [PiLp.sub_apply, phase_apply']
      ring
    rw [e, norm_mul, mul_pow]
    congr 1
    cases hh : h u <;> cases hh' : h' u <;> simp_all <;> norm_num
  have hS : ∀ u ∈ D, 0 ≤ ∑ a : W, ‖ψ (u, a)‖ ^ 2 :=
    fun u _ => Finset.sum_nonneg (fun a _ => by positivity)
  calc ‖phaseOracle h ψ - phaseOracle h' ψ‖
      = Real.sqrt (‖phaseOracle h ψ - phaseOracle h' ψ‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = 2 * Real.sqrt (∑ u ∈ D, ∑ a : W, ‖ψ (u, a)‖ ^ 2) := by
        rw [hsq, Real.sqrt_mul (by norm_num)]
        congr 1
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ ≤ 2 * ∑ u ∈ D, Real.sqrt (∑ a : W, ‖ψ (u, a)‖ ^ 2) := by
        gcongr
        exact sqrt_sum_le_sum_sqrt' D _ hS

end helpers

theorem solution {U W O : Type} [Fintype U] [DecidableEq U] [Fintype W]
    [DecidableEq W] [Fintype O] {Q : ℕ} (A : QueryAlg U W O Q) (h h' : U → Bool) (j : ℕ)
    (hj : j ≤ Q) :
    ‖A.state h j - A.state h' j‖ ≤
      2 * ∑ j' ∈ Finset.range j,
        ∑ u ∈ Finset.univ.filter (fun u => h u ≠ h' u), queryNorm A h j' u := by
  induction j with
  | zero => simp [QueryAlg.state]
  | succ k ih =>
    have hk : k < Q := hj
    have ih' := ih (le_of_lt hk)
    have e1 : A.state h (k + 1) = A.unitary ⟨k, hk⟩ (phaseOracle h (A.state h k)) := by
      simp [QueryAlg.state, hk]
    have e2 : A.state h' (k + 1) = A.unitary ⟨k, hk⟩ (phaseOracle h' (A.state h' k)) := by
      simp [QueryAlg.state, hk]
    rw [e1, e2, ← map_sub, LinearIsometryEquiv.norm_map]
    have hstep : ‖phaseOracle h (A.state h k) - phaseOracle h' (A.state h k)‖ ≤
        2 * ∑ u ∈ Finset.univ.filter (fun u => h u ≠ h' u), queryNorm A h k u := by
      have := norm_phase_diff' h h' (A.state h k)
      simpa [queryNorm] using this
    have hiso : ‖phaseOracle h' (A.state h k) - phaseOracle h' (A.state h' k)‖ =
        ‖A.state h k - A.state h' k‖ := by
      rw [phase_sub', norm_phase']
    calc ‖phaseOracle h (A.state h k) - phaseOracle h' (A.state h' k)‖
        ≤ ‖phaseOracle h (A.state h k) - phaseOracle h' (A.state h k)‖ +
          ‖phaseOracle h' (A.state h k) - phaseOracle h' (A.state h' k)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * ∑ u ∈ Finset.univ.filter (fun u => h u ≠ h' u), queryNorm A h k u +
          2 * ∑ j' ∈ Finset.range k,
            ∑ u ∈ Finset.univ.filter (fun u => h u ≠ h' u), queryNorm A h j' u := by
          rw [hiso]
          exact add_le_add hstep ih'
      _ = 2 * ∑ j' ∈ Finset.range (k + 1),
            ∑ u ∈ Finset.univ.filter (fun u => h u ≠ h' u), queryNorm A h j' u := by
          rw [Finset.sum_range_succ]
          ring

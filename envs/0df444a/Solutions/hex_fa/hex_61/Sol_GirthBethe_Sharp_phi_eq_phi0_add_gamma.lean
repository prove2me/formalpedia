-- Prove2me | solution 1 for GirthBethe.Sharp.phi_eq_phi0_add_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:13:12.183178+00:00
-- url     : https://prove2.me/submissions/9fd04b99-cfe8-46e6-bcce-86146a1d22c2

import Mathlib
import Definitions.hex_93.hex_6b.Def_GirthBethe_Sharp_MatchingLaw

open Finset GirthBethe.Sharp

namespace GBx_EQ36
open scoped Classical


variable {L R : Type*} [Fintype L] [Fintype R]

lemma localBethe_eq {ι : Type*} [Fintype ι] (q : ι → ℝ) :
    localBethe q = ∑ i, (Real.negMulLog (q i) + (1 - q i) * Real.log (1 - q i)) := by
  unfold localBethe shannon compEntropy FuchsThesis.Types.entropy
  rw [← Finset.sum_sub_distrib]; congr 1; ext i; ring

lemma sum_vertex_edge (E : Finset (L × R)) (f : Edge E → ℝ) :
    ∑ v : L ⊕ R, ∑ e : IncEdge E v, f e.1 = 2 * ∑ e : Edge E, f e := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ u : L, ∑ e : IncEdge E (Sum.inl u), f e.1 = ∑ e, f e := by
    rw [← Finset.sum_fiberwise univ (fun e : Edge E => e.1.1) f]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact (Finset.sum_subtype (univ.filter fun e : Edge E => e.1.1 = u)
      (by intro x; simp [Inc]) f).symm
  have h2 : ∑ w : R, ∑ e : IncEdge E (Sum.inr w), f e.1 = ∑ e, f e := by
    rw [← Finset.sum_fiberwise univ (fun e : Edge E => e.1.2) f]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact (Finset.sum_subtype (univ.filter fun e : Edge E => e.1.2 = u)
      (by intro x; simp [Inc]) f).symm
  rw [h1, h2]; ring

lemma betheEntropy_eq (E : Finset (L × R)) (p : Edge E → ℝ) :
    betheEntropy E p = (1 / 2) * ∑ v, localBethe (localVec p v) := by
  simp only [localBethe_eq, localVec]
  rw [sum_vertex_edge E (fun e => Real.negMulLog (p e) + (1 - p e) * Real.log (1 - p e))]
  unfold betheEntropy
  rw [← mul_assoc]; norm_num
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [Real.negMulLog]

lemma phi_eq (g : ℕ) (hg : (g : ℝ) ≠ 0) (E : Finset (L × R)) (p : Edge E → ℝ) :
    phi g E p = phi0 g E p + (1 / (g : ℝ)) * ∑ v, gammaFun (localVec p v) := by
  unfold phi phi0
  rw [betheEntropy_eq]
  simp only [localBethe, gammaFun, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  field_simp
  ring

end GBx_EQ36

open scoped Classical in
theorem solution {L R : Type*} [Fintype L] [Fintype R]
    (g : ℕ) (hg : g ≠ 0) (E : Finset (L × R)) (p : Edge E → ℝ) :
    phi g E p = phi0 g E p + (1 / (g : ℝ)) * ∑ v : L ⊕ R, gammaFun (localVec p v) :=
  GBx_EQ36.phi_eq g (by exact_mod_cast hg) E p

-- Prove2me | solution 1 for GivenDegreeSeq.MeanPolytope.gradient_fy
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:45:06.313876+00:00
-- url     : https://prove2.me/submissions/dd73ebc4-7300-4a2d-9204-b4a053c5c9e2

import Mathlib
import Definitions.hex_07.hex_ed.Def_GivenDegreeSeq_MeanPolytope_Model

open GivenDegreeSeq.MeanPolytope

lemma gds_regroup {n : ℕ} (c : Fin n → Fin n → ℝ) (hc : ∀ i j, c i j = c j i) (v : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), c i j * (v i + v j) =
      ∑ i : Fin n, v i * ∑ j ∈ Finset.univ.erase i, c i j := by
  have hR : ∀ i, v i * ∑ j ∈ Finset.univ.erase i, c i j =
      ∑ j, ((if i < j then c i j * v i else 0) + (if j < i then c j i * v i else 0)) := by
    intro i
    rw [Finset.mul_sum, ← Finset.filter_ne', Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne', not_lt.2 h.le, mul_comm]
    · simp
    · simp [h, h.ne, not_lt.2 h.le, mul_comm, hc i j]
  simp_rw [hR, Finset.sum_add_distrib, Finset.sum_filter, mul_add]
  rw [Finset.sum_comm (f := fun i j : Fin n => if j < i then c j i * v i else (0:ℝ))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem solution {n : ℕ} (y : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun z : EuclideanSpace ℝ (Fin n) => fy y z.ofLp) x = WithLp.toLp 2 (y - g x.ofLp) := by
  have hp : ∀ i, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => z.ofLp i) (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  set c : Fin n → Fin n → ℝ := fun i j =>
    Real.exp (x.ofLp i + x.ofLp j) / (1 + Real.exp (x.ofLp i + x.ofLp j)) with hcdef
  have hl : ∀ i j, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => Real.log (1 + Real.exp (z.ofLp i + z.ofLp j)))
      (c i j • ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) + EuclideanSpace.proj j)) x := by
    intro i j
    have h1 := (((hp i).fun_add (hp j)).exp.const_add 1).log (by positivity)
    refine h1.congr_fderiv ?_
    rw [smul_smul, inv_mul_eq_div]
  have hf : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => fy y z.ofLp)
      (∑ i, y i • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) -
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          c i j • ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) + EuclideanSpace.proj j)) x := by
    unfold fy
    refine (HasFDerivAt.fun_sum fun i _ => ?_).sub (HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => hl i j)
    simpa [smul_eq_mul, mul_comm] using (hp i).mul_const (y i)
  refine (hasGradientAt_iff_hasFDerivAt.mpr (hf.congr_fderiv ?_)).gradient
  ext v
  have key := gds_regroup c (fun i j => by simp only [hcdef, add_comm]) v.ofLp
  simp only [mul_add] at key
  simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, add_apply,
    EuclideanSpace.proj, smul_eq_mul, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
    PiLp.proj_apply, mul_add, key, Pi.sub_apply, RCLike.inner_apply,
    conj_trivial]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [g, hcdef]
  ring

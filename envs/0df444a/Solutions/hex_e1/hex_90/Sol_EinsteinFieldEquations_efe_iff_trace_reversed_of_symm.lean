-- Prove2me | solution 1 for EinsteinFieldEquations.efe_iff_trace_reversed_of_symm
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-11T16:21:43.576147+00:00
-- url     : https://prove2.me/submissions/5d03271d-03ee-4519-a193-aa030bf823fc

import Definitions.hex_d1.hex_67.Def_efe_geometry

namespace EFEAux

open EinsteinFieldEquations

lemma metricTrace_g (g : Tensor2Field) (x : Coord) (hg : IsUnit (g x).det) (hsymm : (g x).IsSymm) :
    metricTrace g g x = 4 := by
  unfold metricTrace
  have hinv := Matrix.nonsing_inv_mul (g x) hg
  calc ∑ a, ∑ b, (g x)⁻¹ a b * (g x) a b
      = ∑ a, ∑ b, (g x)⁻¹ a b * (g x) b a := by
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        rw [hsymm.apply b a]
    _ = ∑ a, ((g x)⁻¹ * (g x)) a a := by
        refine Finset.sum_congr rfl (fun a _ => ?_); rw [Matrix.mul_apply]
    _ = ∑ a, (1 : Matrix (Fin 4) (Fin 4) ℝ) a a := by rw [hinv]
    _ = 4 := by simp [Matrix.one_apply_eq]

lemma scalar_eq (g : Tensor2Field) (x : Coord) :
    scalarCurvature g x = ∑ a, ∑ b, (g x)⁻¹ a b * ricci g a b x := by
  unfold scalarCurvature metricTrace
  simp [Matrix.of_apply]

lemma contract (g T : Tensor2Field) (x : Coord) (hg : IsUnit (g x).det) (hsymm : (g x).IsSymm)
    (c1 c2 c3 : ℝ) :
    (∑ a, ∑ b, (g x)⁻¹ a b * (c1 * ricci g a b x + c2 * (g x) a b + c3 * T x a b))
    = c1 * scalarCurvature g x + c2 * 4 + c3 * metricTrace g T x := by
  have hgg := metricTrace_g g x hg hsymm
  rw [scalar_eq g x, ← hgg]
  show _ = c1 * (∑ a, ∑ b, (g x)⁻¹ a b * ricci g a b x)
    + c2 * metricTrace g g x + c3 * metricTrace g T x
  unfold metricTrace
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))

end EFEAux

open EinsteinFieldEquations

theorem solution (g T : Tensor2Field) (Lam kappa : ℝ) (x : Coord)
    (hg : IsUnit (g x).det) (hsymm : (g x).IsSymm) :
    SatisfiesEFE g Lam kappa T x ↔
      ∀ a b : Fin 4, ricci g a b x
        = kappa * (T x a b - (1 / 2 : ℝ) * metricTrace g T x * (g x) a b)
          + Lam * (g x) a b := by
  have hR : SatisfiesEFE g Lam kappa T x → scalarCurvature g x = 4 * Lam - kappa * metricTrace g T x := by
    intro h
    have hzero : (∑ a, ∑ b, (g x)⁻¹ a b *
        (1 * ricci g a b x + (Lam - (1/2:ℝ) * scalarCurvature g x) * (g x) a b + (-kappa) * T x a b)) = 0 := by
      refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
      have hab := h a b
      simp only [einsteinTensor] at hab
      have : (1 * ricci g a b x + (Lam - (1/2:ℝ) * scalarCurvature g x) * (g x) a b
          + (-kappa) * T x a b) = 0 := by linear_combination hab
      rw [this, mul_zero]
    rw [EFEAux.contract g T x hg hsymm 1 (Lam - (1/2:ℝ) * scalarCurvature g x) (-kappa)] at hzero
    linarith [hzero]
  constructor
  · intro h a b
    have hRv := hR h
    have hab := h a b
    simp only [einsteinTensor] at hab
    rw [hRv] at hab
    linear_combination hab
  · intro h
    have hRv : scalarCurvature g x = 4 * Lam - kappa * metricTrace g T x := by
      have hzero : (∑ a, ∑ b, (g x)⁻¹ a b *
          (1 * ricci g a b x + ((1/2:ℝ) * kappa * metricTrace g T x - Lam) * (g x) a b + (-kappa) * T x a b)) = 0 := by
        refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
        have hab := h a b
        have : (1 * ricci g a b x + ((1/2:ℝ) * kappa * metricTrace g T x - Lam) * (g x) a b
            + (-kappa) * T x a b) = 0 := by
          rw [hab]; ring
        rw [this, mul_zero]
      rw [EFEAux.contract g T x hg hsymm 1 ((1/2:ℝ) * kappa * metricTrace g T x - Lam) (-kappa)] at hzero
      linarith [hzero]
    intro a b
    simp only [einsteinTensor]
    rw [h a b, hRv]
    ring

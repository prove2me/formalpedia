-- Prove2me | solution 1 for Arxiv1803_10134.foldy_lax_vector_form
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-01T20:07:59.195939+00:00
-- url     : https://prove2.me/submissions/7eb5a263-16cb-47ec-a847-d45350216294

import Mathlib
import Definitions.hex_eb.hex_de.Def_Arxiv1803_10134_Basic

open Complex MeasureTheory Filter Topology
open Arxiv1803_10134

private lemma prefactorB_pos (rho0 cp cs om : ℝ) (hrho0 : 0 < rho0) (hcp : 0 < cp)
    (hcs : 0 < cs) (hom : 0 < om) : 0 < prefactorB rho0 cp cs om := by
  unfold prefactorB
  have hden : 0 < 1 + 2 * (cp / cs) ^ 3 := by positivity
  positivity

private lemma prefactorB_mul_greenPref (rho0 cp cs om : ℝ) (hrho0 : 0 < rho0) (hcp : 0 < cp)
    (hcs : 0 < cs) (hom : 0 < om) :
    prefactorB rho0 cp cs om * (om / (12 * Real.pi * rho0 * cp ^ 3)) =
      1 / (1 + 2 * (cp / cs) ^ 3) := by
  unfold prefactorB
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hrho : rho0 ≠ 0 := hrho0.ne'
  have hcp' : cp ≠ 0 := hcp.ne'
  have hom' : om ≠ 0 := hom.ne'
  have hden : 1 + 2 * (cp / cs) ^ 3 ≠ 0 := by positivity
  field_simp

theorem solution {N : ℕ} (rho0 cp cs om om0 gam0 : ℝ) (hrho0 : 0 < rho0)
    (hcp : 0 < cp) (hcs : 0 < cs) (hom : 0 < om) (hom0 : 0 < om0) (hgam0 : 0 < gam0)
    (r : Fin N → Space) (hr : Function.Injective r) :
    (∀ u v : Idx N → ℂ, IsFoldyLaxSolution rho0 cp cs om0 gam0 om r u v ↔
      u = v + (polarizability (prefactorB rho0 cp cs om) om0 gam0 om /
          (prefactorB rho0 cp cs om : ℂ)) •
        (greenMatrix rho0 cp cs om r - I • (1 : Matrix (Idx N) (Idx N) ℂ)).mulVec u) ∧
    (∀ (m n : Fin N) (a b : Fin 3), greenMatrix rho0 cp cs om r (m, a) (n, b) =
      (if m = n then (if a = b then I else 0) else 0) +
      (if m = n then 0 else ((1 / (1 + 2 * (cp / cs) ^ 3) : ℝ) : ℂ) *
        (compressivePart cp om (r m - r n) a b +
          ((2 * (cp / cs) ^ 3 : ℝ) : ℂ) * shearPart cs om (r m - r n) a b))) ∧
    (∀ rho0' : ℝ, 0 < rho0' → greenMatrix rho0' cp cs om r = greenMatrix rho0 cp cs om r) := by
  have hBne : (prefactorB rho0 cp cs om : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (prefactorB_pos rho0 cp cs om hrho0 hcp hcs hom).ne'
  have hGform : ∀ (rho : ℝ), 0 < rho → ∀ (m n : Fin N) (a b : Fin 3),
      greenMatrix rho cp cs om r (m, a) (n, b) =
      (if m = n then (if a = b then I else 0) else 0) +
      (if m = n then 0 else ((1 / (1 + 2 * (cp / cs) ^ 3) : ℝ) : ℂ) *
        (compressivePart cp om (r m - r n) a b +
          ((2 * (cp / cs) ^ 3 : ℝ) : ℂ) * shearPart cs om (r m - r n) a b)) := by
    intro rho hrho m n a b
    simp only [greenMatrix, Matrix.of_apply]
    by_cases hmn : m = n
    · simp [hmn]
    · simp only [hmn, ↓reduceIte, zero_add, greenTensor, Matrix.smul_apply, Matrix.add_apply,
        smul_eq_mul]
      rw [← mul_assoc, ← Complex.ofReal_mul,
        prefactorB_mul_greenPref rho cp cs om hrho hcp hcs hom]
  refine ⟨?_, hGform rho0 hrho0, ?_⟩
  · intro u v
    constructor
    · intro hFL
      funext ⟨m, a⟩
      have hma := hFL m a
      rw [hma]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, greenMatrix, Matrix.of_apply]
      rw [Fintype.sum_prod_type]
      have hsum : ∑ x : Fin N, ∑ y : Fin 3,
          ((if m = x then if a = y then I else 0
            else (prefactorB rho0 cp cs om : ℂ) * greenTensor rho0 cp cs om (r m) (r x) a y) -
            I * if (m, a) = (x, y) then (1 : ℂ) else 0) * u (x, y) =
          (prefactorB rho0 cp cs om : ℂ) *
            ∑ n ∈ Finset.univ.filter (fun n => n ≠ m), ∑ b : Fin 3,
              greenTensor rho0 cp cs om (r m) (r n) a b * u (n, b) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hxm : x = m
        · subst hxm
          simp only [↓reduceIte, ne_eq, not_true_eq_false, mul_zero]
          refine Finset.sum_eq_zero fun y _ => ?_
          by_cases hay : a = y
          · subst hay; simp
          · simp [hay]
        · have hmx : m ≠ x := Ne.symm hxm
          simp only [hmx, ↓reduceIte, hxm, ne_eq, not_false_eq_true, Prod.mk.injEq, false_and,
            mul_zero, sub_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
      rw [hsum]
      congr 1
      field_simp [hBne]
    · intro hvec m a
      have hma := congr_fun hvec (m, a)
      rw [hma]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, greenMatrix, Matrix.of_apply]
      rw [Fintype.sum_prod_type]
      have hsum : ∑ x : Fin N, ∑ y : Fin 3,
          ((if m = x then if a = y then I else 0
            else (prefactorB rho0 cp cs om : ℂ) * greenTensor rho0 cp cs om (r m) (r x) a y) -
            I * if (m, a) = (x, y) then (1 : ℂ) else 0) * u (x, y) =
          (prefactorB rho0 cp cs om : ℂ) *
            ∑ n ∈ Finset.univ.filter (fun n => n ≠ m), ∑ b : Fin 3,
              greenTensor rho0 cp cs om (r m) (r n) a b * u (n, b) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hxm : x = m
        · subst hxm
          simp only [↓reduceIte, ne_eq, not_true_eq_false, mul_zero]
          refine Finset.sum_eq_zero fun y _ => ?_
          by_cases hay : a = y
          · subst hay; simp
          · simp [hay]
        · have hmx : m ≠ x := Ne.symm hxm
          simp only [hmx, ↓reduceIte, hxm, ne_eq, not_false_eq_true, Prod.mk.injEq, false_and,
            mul_zero, sub_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
      rw [hsum]
      congr 1
      field_simp [hBne]
  · intro rho0' hrho0'
    ext ⟨m, a⟩ ⟨n, b⟩
    rw [hGform rho0' hrho0' m n a b, hGform rho0 hrho0 m n a b]

-- Prove2me | solution 1 for NonlinearICAAux.conditionally_exponential_linear_indeterminacy
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:19:02.580684+00:00
-- url     : https://prove2.me/submissions/a341cada-96c2-42bd-894f-09afcf24d265

import Mathlib
import Definitions.hex_79.hex_2f.Def_NonlinearICAAux_Basic

open MeasureTheory
open scoped ENNReal

namespace NonlinearICAAux

theorem _root_.solution {n m k : ℕ} (μ : Measure (Fin m → ℝ))
    [IsProbabilityMeasure μ] (q : Fin n → ℝ → (Fin m → ℝ) → ℝ) (f : (Fin n → ℝ) ≃ (Fin n → ℝ))
    (hM : IsAuxICAModel μ q f)
    (Q : Fin n → ℝ → ℝ) (Z : Fin n → (Fin m → ℝ) → ℝ) (qt : Fin n → Fin k → ℝ → ℝ)
    (lam : Fin n → Fin k → (Fin m → ℝ) → ℝ)
    (hce : ∀ i, IsCondExpWith q i (Q i) (Z i) (qt i) (lam i))
    (hL : ∃ (u₀ : Fin m → ℝ) (us : Fin n × Fin k → (Fin m → ℝ)), IsUnit (lamBar lam u₀ us)) :
    (∃ (ht : (Fin n → ℝ) → (Fin n × Fin k → ℝ)) (v : (Fin m → ℝ) → (Fin n × Fin k → ℝ))
        (a : (Fin n → ℝ) → ℝ) (b : (Fin m → ℝ) → ℝ),
        ∀ x u, logRatio μ q f x u = regExp ht v a b x u) ∧
    (∀ (ht : (Fin n → ℝ) → (Fin n × Fin k → ℝ)) (v : (Fin m → ℝ) → (Fin n × Fin k → ℝ))
        (a : (Fin n → ℝ) → ℝ) (b : (Fin m → ℝ) → ℝ),
        (∀ x u, regExp ht v a b x u = logRatio μ q f x u) →
        ∃ (A : Matrix (Fin n × Fin k) (Fin n × Fin k) ℝ) (c : Fin n × Fin k → ℝ),
          ∀ x, sstatVec qt (f.symm x) = A.mulVec (ht x) - c) := by
  have hjac : ∀ x, absJacDet f.symm x ≠ 0 := by
    intro x
    have hf : DifferentiableAt ℝ f (f.symm x) := (hM.1.1.differentiable (by simp)).differentiableAt
    have hfs : DifferentiableAt ℝ f.symm x := (hM.1.2.differentiable (by simp)).differentiableAt
    have hcomp : fderiv ℝ (f ∘ f.symm) x = (fderiv ℝ f (f.symm x)).comp (fderiv ℝ f.symm x) :=
      fderiv_comp x hf hfs
    have hid : (f : (Fin n → ℝ) → (Fin n → ℝ)) ∘ f.symm = id := funext f.apply_symm_apply
    rw [hid, fderiv_id] at hcomp
    have hdet := congr_arg (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) =>
      LinearMap.det (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) hcomp
    change LinearMap.det LinearMap.id = LinearMap.det
      ((fderiv ℝ f (f.symm x) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).comp
        (fderiv ℝ f.symm x : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) at hdet
    rw [LinearMap.det_id, LinearMap.det_comp] at hdet
    rw [absJacDet, abs_ne_zero]
    intro h0
    rw [h0, mul_zero] at hdet
    exact one_ne_zero hdet
  have hmarg : ∀ s, margDensityS μ q s ≠ 0 := by
    intro s
    have hpos : 0 < margDensityS μ q s := by
      rw [margDensityS,
        integral_pos_iff_support_of_nonneg (fun u => Real.exp_nonneg _) (hM.2.2.2 s)]
      have hsupp : Function.support (fun u => Real.exp (condLogDensityS q s u)) = Set.univ :=
        Set.eq_univ_of_forall (fun u => Real.exp_ne_zero _)
      rw [hsupp, measure_univ]
      exact zero_lt_one
    exact ne_of_gt hpos
  let C : Fin n → (Fin m → ℝ) → ℝ := fun i u => ∫ t, Real.exp (q i t u)
  have hC : ∀ i u, C i u ≠ 0 := by
    intro i u h0
    have hcm0 := (hce i).2.2.2 u 0
    unfold condMarginal at hcm0
    change Real.exp (q i 0 u) / C i u = _ at hcm0
    rw [h0, div_zero] at hcm0
    have hpos : 0 < Q i 0 / Z i u * Real.exp (∑ j, qt i j 0 * lam i j u) :=
      mul_pos (div_pos ((hce i).1 0) ((hce i).2.1 u)) (Real.exp_pos _)
    exact (ne_of_gt hpos) hcm0.symm
  have hq : ∀ i u s, q i s u =
      (∑ j, qt i j s * lam i j u) + Real.log (Q i s) + (Real.log (C i u) - Real.log (Z i u)) := by
    intro i u s
    have hcm := congr_arg Real.log ((hce i).2.2.2 u s)
    unfold condMarginal at hcm
    change Real.log (Real.exp (q i s u) / C i u) = _ at hcm
    have hQ : Q i s ≠ 0 := ne_of_gt ((hce i).1 s)
    have hZ : Z i u ≠ 0 := ne_of_gt ((hce i).2.1 u)
    rw [Real.log_div (Real.exp_ne_zero _) (hC i u), Real.log_exp,
        Real.log_mul (div_ne_zero hQ hZ) (Real.exp_ne_zero _),
        Real.log_div hQ hZ, Real.log_exp] at hcm
    linarith
  let ht₀ : (Fin n → ℝ) → (Fin n × Fin k → ℝ) := fun x => sstatVec qt (f.symm x)
  let v₀ : (Fin m → ℝ) → (Fin n × Fin k → ℝ) := lamVec lam
  let a₀ : (Fin n → ℝ) → ℝ := fun x =>
    (∑ i, Real.log (Q i (f.symm x i))) - Real.log (margDensityS μ q (f.symm x))
  let b₀ : (Fin m → ℝ) → ℝ := fun u => ∑ i, (Real.log (C i u) - Real.log (Z i u))
  have hlog : ∀ x u, logRatio μ q f x u = regExp ht₀ v₀ a₀ b₀ x u := by
    intro x u
    have hlr : logRatio μ q f x u =
        condLogDensityS q (f.symm x) u - Real.log (margDensityS μ q (f.symm x)) := by
      unfold logRatio condDensityX margDensityX
      rw [Real.log_mul (Real.exp_ne_zero _) (hjac x),
          Real.log_mul (hmarg (f.symm x)) (hjac x),
          Real.log_exp]
      ring
    have hcond : condLogDensityS q (f.symm x) u =
        (∑ i, ∑ j, qt i j (f.symm x i) * lam i j u) +
        (∑ i, Real.log (Q i (f.symm x i))) + b₀ u := by
      unfold condLogDensityS b₀
      rw [Finset.sum_congr rfl (fun i _ => hq i u (f.symm x i)),
          Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hprod : (∑ p : Fin n × Fin k, ht₀ x p * v₀ u p) =
        ∑ i, ∑ j, qt i j (f.symm x i) * lam i j u := by
      unfold ht₀ v₀ sstatVec lamVec
      exact Fintype.sum_prod_type _
    unfold regExp a₀
    rw [hlr, hcond, hprod]
    ring
  refine ⟨⟨ht₀, v₀, a₀, b₀, hlog⟩, ?_⟩
  intro ht v a b hreg
  rcases hL with ⟨u₀, us, hLu⟩
  let L : Matrix (Fin n × Fin k) (Fin n × Fin k) ℝ := lamBar lam u₀ us
  rcases hLu.exists_right_inv with ⟨L_inv, hLinv⟩
  let W : Matrix (Fin n × Fin k) (Fin n × Fin k) ℝ := L_inv.transpose
  let V : Matrix (Fin n × Fin k) (Fin n × Fin k) ℝ := fun l p => v (us l) p - v u₀ p
  let d : Fin n × Fin k → ℝ := fun l => (b₀ (us l) - b₀ u₀) - (b (us l) - b u₀)
  refine ⟨W * V, W.mulVec d, ?_⟩
  intro x
  have hdiff : L.transpose.mulVec (sstatVec qt (f.symm x)) = V.mulVec (ht x) - d := by
    ext l
    have hLvec : (L.transpose.mulVec (sstatVec qt (f.symm x))) l =
        (∑ p, ht₀ x p * v₀ (us l) p) - (∑ p, ht₀ x p * v₀ u₀ p) := by
      change (∑ p, (L p l) * sstatVec qt (f.symm x) p) = _
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      unfold L lamBar ht₀ v₀ sstatVec lamVec
      ring
    have hVvec : (V.mulVec (ht x)) l =
        (∑ p, ht x p * v (us l) p) - (∑ p, ht x p * v u₀ p) := by
      change (∑ p, V l p * ht x p) = _
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      unfold V
      ring
    have heq1 : regExp ht v a b x (us l) = regExp ht₀ v₀ a₀ b₀ x (us l) :=
      (hreg x (us l)).trans (hlog x (us l))
    have heq0 : regExp ht v a b x u₀ = regExp ht₀ v₀ a₀ b₀ x u₀ :=
      (hreg x u₀).trans (hlog x u₀)
    unfold regExp at heq1 heq0
    change (L.transpose.mulVec (sstatVec qt (f.symm x))) l = (V.mulVec (ht x)) l - d l
    unfold d
    linarith [hLvec, hVvec, heq1, heq0]
  have hWL : W * L.transpose = 1 := by
    unfold W
    rw [← Matrix.transpose_mul, hLinv, Matrix.transpose_one]
  calc sstatVec qt (f.symm x)
      = (1 : Matrix (Fin n × Fin k) (Fin n × Fin k) ℝ).mulVec (sstatVec qt (f.symm x)) := by
        rw [Matrix.one_mulVec]
    _ = (W * L.transpose).mulVec (sstatVec qt (f.symm x)) := by
        rw [hWL]
    _ = W.mulVec (L.transpose.mulVec (sstatVec qt (f.symm x))) := by
        simp only [Matrix.mulVec_mulVec]
    _ = W.mulVec (V.mulVec (ht x) - d) := by
        rw [hdiff]
    _ = W.mulVec (V.mulVec (ht x)) - W.mulVec d := by
        rw [Matrix.mulVec_sub]
    _ = (W * V).mulVec (ht x) - W.mulVec d := by
        simp only [Matrix.mulVec_mulVec]

end NonlinearICAAux

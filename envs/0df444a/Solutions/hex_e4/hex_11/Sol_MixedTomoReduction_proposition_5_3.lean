-- Prove2me | solution 1 for MixedTomoReduction.proposition_5_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:30:40.757248+00:00
-- url     : https://prove2.me/submissions/eaa9111a-0ecf-46a4-85e7-f90307b7f179

import Mathlib
import Definitions.hex_d2.hex_e1.Def_MixedTomoReduction_Estimators

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Every continuous function is integrable for the uniform measure on unit vectors. -/
lemma p53_integrable (d : ℕ) (g : (Fin d → ℂ) → ℂ) (hg : Continuous g) :
    Integrable g (uniformPure (Fin d)) := by
  unfold uniformPure
  split_ifs with h
  · rw [integrable_map_measure hg.aestronglyMeasurable (continuous_orbit _ _).aemeasurable]
    exact (hg.comp (continuous_orbit _ _)).integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))
  · exact integrable_zero_measure

lemma p53_contP (d n : ℕ) (p q : Word (Fin d) n) :
    Continuous (fun u : Fin d → ℂ => tensorPower n (MixedCloning.Optimal.pure u) p q) := by
  unfold tensorPower MixedCloning.Optimal.pure
  fun_prop

lemma p53_contG (d n k : ℕ) (p q : Word (Fin d) k) :
    Continuous (fun u : Fin d → ℂ => tensorPower k (gpsEst n u) p q) := by
  unfold tensorPower gpsEst MixedCloning.Optimal.pure
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

/-- `tr(A B)` is real for Hermitian `A`, `B`. -/
lemma p53_trace_real {a : Type} [Fintype a] (A B : Matrix a a ℂ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) : (((A * B).trace).re : ℂ) = (A * B).trace := by
  have h : star ((A * B).trace) = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    have him := congrArg Complex.im h
    rw [Complex.star_def, Complex.conj_im] at him
    linarith

lemma p53_tensorPower_herm {a : Type} [Fintype a] (n : ℕ) (u : a → ℂ) :
    (tensorPower n (MixedCloning.Optimal.pure u)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, tensorPower, MixedCloning.Optimal.pure]
  rw [star_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  simp [mul_comm]

/-- `Word a (n + k) ≃ Word a n × Word a k`. -/
def p53_split (a : Type) (n k : ℕ) : Word a (n + k) ≃ Word a n × Word a k where
  toFun c := (fun t => c (Fin.castAdd k t), fun t => c (Fin.natAdd n t))
  invFun p := Fin.append p.1 p.2
  left_inv c := Fin.append_castAdd_natAdd
  right_inv p := by
    ext t
    · simp [Fin.append_left]
    · simp [Fin.append_right]

end MixedTomoReduction

open MixedTomoReduction

/-- Proposition 5.3 (p. 31): `E σ̂_v^{⊗k} = tr_{1…n}(M^{(k)}_mom · ψ_sym ⊗ I_d^{⊗k})`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem solution (d n k : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (ψ : Op (Word (Fin d) n)) (hψ : IsSymState n ψ) :
    hayashiMean n ψ (fun v => tensorPower k (gpsEst n v)) =
      traceFirst n k (momentOp n k * tensorAppend ψ (1 : Op (Word (Fin d) k))) := by
  have hherm : ψ.IsHermitian := hψ.1.1.isHermitian
  ext i j
  -- the common integrand
  set F : (Fin d → ℂ) → ℂ := fun u => (symDim (Fin d) n : ℂ) *
    ((∑ z : Word (Fin d) n, ∑ c : Word (Fin d) n,
      tensorPower n (MixedCloning.Optimal.pure u) z c * ψ c z) *
        tensorPower k (gpsEst n u) i j) with hF
  have hL : hayashiMean n ψ (fun v => tensorPower k (gpsEst n v)) i j =
      ∫ u, F u ∂(uniformPure (Fin d)) := by
    unfold hayashiMean opIntegral
    congr 1
    funext u
    simp only [Matrix.smul_apply, smul_eq_mul, hayashiWeight, hF]
    push_cast
    rw [p53_trace_real _ _ (p53_tensorPower_herm n u) hherm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    ring
  have hR : traceFirst n k (momentOp n k * tensorAppend ψ (1 : Op (Word (Fin d) k))) i j =
      ∫ u, F u ∂(uniformPure (Fin d)) := by
    -- expand the right-hand side
    have hstep1 : traceFirst n k (momentOp n k * tensorAppend ψ (1 : Op (Word (Fin d) k))) i j =
        ∑ z : Word (Fin d) n, ∑ c : Word (Fin d) n,
          ((symDim (Fin d) n : ℂ) * ∫ u, tensorPower n (MixedCloning.Optimal.pure u) z c *
            tensorPower k (gpsEst n u) i j ∂(uniformPure (Fin d))) * ψ c z := by
      unfold traceFirst
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Matrix.mul_apply]
      have hA : ∀ (c : Word (Fin d) n) (c2 : Word (Fin d) k),
          (fun t => Fin.append c c2 (Fin.castAdd k t)) = c :=
        fun c c2 => funext fun t => Fin.append_left c c2 t
      have hB : ∀ (c : Word (Fin d) n) (c2 : Word (Fin d) k),
          (fun t => Fin.append c c2 (Fin.natAdd n t)) = c2 :=
        fun c c2 => funext fun t => Fin.append_right c c2 t
      rw [← (p53_split (Fin d) n k).symm.sum_comp]
      simp only [p53_split, Equiv.coe_fn_symm_mk]
      rw [Fintype.sum_prod_type]
      dsimp only
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single j]
      · simp only [momentOp, opIntegral, Matrix.smul_apply, smul_eq_mul, tensorAppend, hA, hB]
        rw [Matrix.one_apply]
        simp only [hB]
        rw [if_pos trivial, mul_one]
      · intro c2 _ hc2
        simp only [tensorAppend, hA, hB]
        rw [Matrix.one_apply]
        simp only [hB]
        rw [if_neg hc2, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hstep1]
    -- move the finite sums inside the integral
    have hint : ∀ z c : Word (Fin d) n, Integrable (fun u => (symDim (Fin d) n : ℂ) *
        (tensorPower n (MixedCloning.Optimal.pure u) z c * tensorPower k (gpsEst n u) i j) *
          ψ c z) (uniformPure (Fin d)) := by
      intro z c
      apply p53_integrable
      exact ((continuous_const.mul ((p53_contP d n z c).mul (p53_contG d n k i j))).mul
        continuous_const)
    have hF' : F = fun u => ∑ z : Word (Fin d) n, ∑ c : Word (Fin d) n,
        (symDim (Fin d) n : ℂ) *
          (tensorPower n (MixedCloning.Optimal.pure u) z c * tensorPower k (gpsEst n u) i j) *
            ψ c z := by
      funext u
      simp only [hF, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [hF', integral_finsetSum]
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [integral_mul_const, integral_const_mul]
      · intro c _
        exact hint z c
    · intro z _
      exact integrable_finsetSum _ (fun c _ => hint z c)
  rw [hL, hR]

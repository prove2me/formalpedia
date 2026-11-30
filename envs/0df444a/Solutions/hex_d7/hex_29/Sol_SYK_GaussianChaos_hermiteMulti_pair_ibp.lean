-- Prove2me | solution 1 for SYK.GaussianChaos.hermiteMulti_pair_ibp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:07:28.586133+00:00
-- url     : https://prove2.me/submissions/1762368a-e54a-48a4-8108-0a25dddef7ef

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Theorems.hex_7a.hex_34.Thm_SYK_GaussianChaos_coordDeriv_eq_fderiv
public import Theorems.hex_d8.hex_42.Thm_SYK_GaussianChaos_coordDeriv_mul
public import Theorems.hex_98.hex_a9.Thm_SYK_GaussianChaos_hermiteList_multiIndexList
public import Theorems.hex_3a.hex_71.Thm_SYK_GaussianChaos_hermite_coefficient_ibp
section
public section
open MeasureTheory ProbabilityTheory
namespace SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private theorem pow_le_exp_nat_mul (x : ℝ) (n : ℕ) (hx : 0 ≤ x) :
    x ^ n ≤ Real.exp ((n : ℝ) * x) := by
  have h : x ≤ Real.exp x := by
    nlinarith [Real.add_one_le_exp x]
  calc
    x ^ n ≤ (Real.exp x) ^ n := pow_le_pow_left₀ hx h n
    _ = Real.exp ((n : ℝ) * x) := by rw [← Real.exp_nat_mul]
private theorem polynomial_aeval_exp_bound (p : Polynomial ℤ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧
      ∀ x : ℝ, |Polynomial.aeval x p| ≤ C * Real.exp (c * |x|) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨Cp, cp, hCp, hcp, hp⟩ := hp
      obtain ⟨Cq, cq, hCq, hcq, hq⟩ := hq
      refine ⟨Cp + Cq, max cp cq, by positivity, by positivity, ?_⟩
      intro x
      rw [map_add]
      have hpe : Real.exp (cp * |x|) ≤ Real.exp (max cp cq * |x|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      have hqe : Real.exp (cq * |x|) ≤ Real.exp (max cp cq * |x|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
      have hp' := (hp x).trans (mul_le_mul_of_nonneg_left hpe hCp)
      have hq' := (hq x).trans (mul_le_mul_of_nonneg_left hqe hCq)
      nlinarith [abs_add_le (Polynomial.aeval x p) (Polynomial.aeval x q)]
  | monomial n a =>
      refine ⟨|a|, n, abs_nonneg _, by positivity, ?_⟩
      intro x
      simp only [Polynomial.aeval_monomial, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_exp_nat_mul |x| n (abs_nonneg _)) (abs_nonneg _)
omit [DecidableEq ι] in
/-- A single coordinate is bounded by the Euclidean norm. -/
private theorem abs_coord_le_euclidean_norm (g : ι → ℝ) (i : ι) :
    |g i| ≤ ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖ := by
  simpa only [Real.norm_eq_abs] using
    (PiLp.norm_apply_le (WithLp.toLp 2 g : EuclideanSpace ℝ ι) i)
omit [DecidableEq ι] in
/-- A fixed Hermite factor has exponential growth in the disorder norm. -/
private theorem hermite_factor_exp_bound (i : ι) (n : ℕ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ g : ι → ℝ,
      |Polynomial.aeval (g i) (Polynomial.hermite n)| ≤
        C * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖) := by
  obtain ⟨C, c, hC, hc, hp⟩ := polynomial_aeval_exp_bound (Polynomial.hermite n)
  refine ⟨C, c, hC, hc, ?_⟩
  intro g
  exact (hp (g i)).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (abs_coord_le_euclidean_norm g i) hc)) hC)
omit [DecidableEq ι] in
private theorem PolyFunction.smooth {f : (ι → ℝ) → ℝ}
    (hf : PolyFunction f) : ContDiff ℝ ⊤ f := by
  induction hf with
  | const => fun_prop
  | coord => fun_prop
  | sub _ _ hf hh => exact hf.sub hh
  | mul _ _ hf hh => exact hf.mul hh
omit [DecidableEq ι] in
private theorem PolyFunction.expBound {f : (ι → ℝ) → ℝ}
    (hf : PolyFunction f) : ExpBound f := by
  induction hf with
  | const a => exact ExpBound.const a
  | coord i =>
      simpa [ExpBound, Polynomial.hermite_one] using hermite_factor_exp_bound (ι := ι) i 1
  | sub _ _ hf hh => exact hf.sub hh
  | mul _ _ hf hh => exact hf.mul hh
omit [Fintype ι] in
private theorem PolyFunction.deriv_closed [Finite ι] {f : (ι → ℝ) → ℝ}
    (hf : PolyFunction f) (i : ι) : PolyFunction (coordDeriv i f) := by
  have := Fintype.ofFinite ι
  induction hf with
  | const a =>
      change PolyFunction (fun g => deriv (fun _ : ℝ => a) (g i))
      simpa using (PolyFunction.const (ι := ι) 0)
  | coord j =>
      by_cases hij : j = i
      · subst j
        change PolyFunction (fun g => deriv (fun x => (Function.update g i x) i) (g i))
        simpa using (PolyFunction.const (ι := ι) 1)
      · change PolyFunction (fun g => deriv (fun x => (Function.update g i x) j) (g i))
        simpa [Function.update_of_ne hij] using (PolyFunction.const (ι := ι) 0)
  | @sub f h hf hh ihf ihh =>
      have he : coordDeriv i (fun g => f g - h g) =
          fun g => coordDeriv i f g - coordDeriv i h g := by
        funext g
        simp only [coordDeriv_eq_fderiv i ((hf.smooth.sub hh.smooth).of_le (by norm_num)),
          coordDeriv_eq_fderiv i (hf.smooth.of_le (by norm_num)),
          coordDeriv_eq_fderiv i (hh.smooth.of_le (by norm_num)),
          fderiv_fun_sub (hf.smooth.differentiable (by simp) g)
            (hh.smooth.differentiable (by simp) g), sub_apply]
      rw [he]
      exact ihf.sub ihh
  | @mul f h hf hh ihf ihh =>
      have he : coordDeriv i (fun g => f g * h g) =
          fun g => coordDeriv i f g * h g - (-(f g * coordDeriv i h g)) := by
        funext g
        rw [coordDeriv_mul i (hf.smooth.of_le (by norm_num))
          (hh.smooth.of_le (by norm_num))]
        ring
      rw [he]
      exact (ihf.mul hh).sub (by
        simpa using (PolyFunction.const 0).sub (hf.mul ihh))
omit [Fintype ι] in
private theorem polyFunction_hermiteList [Finite ι] (l : List ι) :
    PolyFunction (hermiteList l) := by
  have := Fintype.ofFinite ι
  induction l with
  | nil => exact PolyFunction.const 1
  | cons i l ih => exact ((PolyFunction.coord i).mul ih).sub (ih.deriv_closed i)
omit [DecidableEq ι] in
private theorem expBound_enlarge {f : (ι → ℝ) → ℝ} {C c D d : ℝ}
    (hC : 0 ≤ C) (hCD : C ≤ D) (hcd : c ≤ d)
    (hf : ∀ g, |f g| ≤ C * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖)) :
    ∀ g, |f g| ≤ D * Real.exp (d * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖) := by
  intro g
  exact (hf g).trans (mul_le_mul hCD
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcd (norm_nonneg _)))
    (Real.exp_nonneg _) (hC.trans hCD))
omit [Fintype ι] in
private theorem polyFunction_partialList [Finite ι] (l : List ι) {f : (ι → ℝ) → ℝ}
    (hf : PolyFunction f) : PolyFunction (partialList l f) := by
  have := Fintype.ofFinite ι
  induction l generalizing f with
  | nil => exact hf
  | cons i l ih => exact ih (hf.deriv_closed i)
end SYK.GaussianChaos
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace SYK.GaussianChaos
theorem _root_.solution (α β : ι → ℕ) :
    (∫ g, hermiteMulti α g * hermiteMulti β g
      ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) =
      ∫ g, partialMulti α (hermiteMulti β) g
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have hβ : PolyFunction (hermiteMulti β) := by
    rw [← hermiteList_multiIndexList]
    exact polyFunction_hermiteList (multiIndexList β)
  have hdiff : ContDiff ℝ (↑(∑ i : ι, α i)) (hermiteMulti β) :=
    hβ.smooth.of_le (by simp)
  have hgrowth : ∀ η : ι → ℕ, η ≤ α → ∃ D : ℝ, 0 < D ∧ ∀ g,
      |partialMulti η (hermiteMulti β) g| ≤
        D * Real.exp (D * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖) := by
    intro η _
    obtain ⟨C, c, hC, hc, hb⟩ :=
      (polyFunction_partialList (multiIndexList η) hβ).expBound
    let D := max C c + 1
    have hD : 0 < D := by dsimp [D]; positivity
    refine ⟨D, hD, ?_⟩
    simpa only [partialMulti] using
      expBound_enlarge hC (by dsimp [D]; linarith [le_max_left C c])
        (by dsimp [D]; linarith [le_max_right C c]) hb
  exact hermite_coefficient_ibp α hdiff hgrowth
end SYK.GaussianChaos

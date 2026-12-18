-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P48.fusionEntropies
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T10:35:24.975862+00:00
-- url     : https://prove2.me/submissions/7f8a0e6d-29c4-441b-bb7f-250e99b831b5

import Definitions.hex_40.hex_47.Def_QAlgorithms_Papers_Independent_Intake100_P48
noncomputable section

open QAlgorithms
open QAlgorithms.Papers.Independent.Intake100.P48

open Filter

open scoped Topology ComplexConjugate

attribute [local instance] Classical.propDecidable

variable {A : Type*} [Fintype A] [DecidableEq A]


namespace Charge
open Real Matrix Finset
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1600000

lemma entropy {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) :
    log 2 * vnEntropy (diagonal (fun i => (p i : ℂ))) = ∑ i, p i * (- log (p i)) := by
  let Y := diagonal (fun i => (p i : ℂ))
  have h : Y.IsHermitian := (PosSemidef.diagonal
    (fun i => Complex.zero_le_real.mpr (hp i))).isHermitian
  let V := h.eigenvectorUnitary.val
  have hv : Vᴴ * V = 1 := h.eigenvectorUnitary.property.1
  have hh (g : ℝ → ℝ) : cfc g Y =
      V * diagonal (fun i => (g (h.eigenvalues i):ℂ)) * Vᴴ := by
    rw [h.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    rfl
  have hr := h.roots_charpoly_eq_eigenvalues
  have hd : Y.charpoly.roots = Multiset.map (fun i => (p i:ℂ)) Finset.univ.val := by
    unfold Y
    rw [charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have e := congrArg (fun m : Multiset ℂ => (m.map fun c => c.re * (-log c.re)).sum) (hr.symm.trans hd)
  simp only [Multiset.map_map,Function.comp_def,RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_re] at e
  change log 2 * vnEntropy Y = _
  rw [vnEntropy,hh,trace_mul_cycle,hv,Matrix.one_mul,trace_diagonal,Complex.re_sum]
  trans ∑ i, h.eigenvalues i * (-log (h.eigenvalues i))
  · rw [← sum_neg_distrib,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_re,Real.logb]
    have h2 : 0 < log 2 := log_pos (by norm_num)
    field_simp
  · exact e

variable (f : FusionData A)
def Z := ∑ i, f.dim i ^ 2
def H := ∑ i, f.dim i ^ 2 * log (f.dim i)
def w (a b c : A) := (f.mult a b (f.dual c):ℝ) * f.dim b * f.dim c

lemma row (a b : A) : ∑ c, w f a b c = f.dim a * f.dim b ^ 2 := by
  let e : A ≃ A := ⟨f.dual, f.dual, f.dual_involutive, f.dual_involutive⟩
  rw [← e.sum_comp (fun c => w f a b c),sq,← mul_assoc,← f.dim_character a b, sum_mul]
  refine sum_congr rfl fun c _ => ?_
  change w f a b (f.dual c) = _
  rw [w,f.dual_involutive,f.dim_dual]
  ring

lemma col (a c : A) : ∑ b, w f a b c = f.dim a * f.dim c ^ 2 := by
  have h := f.dim_character (f.dual a) (f.dual c)
  rw [f.dim_dual,f.dim_dual] at h
  rw [sq,← mul_assoc,← h,sum_mul]
  exact sum_congr rfl (fun b _ => by rw [w,f.reciprocity])

lemma innerSum (a : A) (u v : ℝ) :
    ∑ b, ∑ c, w f a b c * (u - v * log (f.dim b) - v * log (f.dim c)) =
      f.dim a * (Z f * u - 2 * v * H f) := by
  have l : ∑ b, ∑ c, w f a b c * (u - v * log (f.dim b)) =
      f.dim a * (Z f * u - v * H f) := by
    simp_rw [← sum_mul,row]
    unfold Z H
    rw [sum_mul,mul_sum,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intros; ring
  have r : ∑ b, ∑ c, w f a b c * (v * log (f.dim c)) = f.dim a * (v * H f) := by
    rw [sum_comm]
    simp_rw [← sum_mul,col]
    unfold H
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intros; ring
  simp_rw [mul_sub _ (u - _) _,sum_sub_distrib]
  rw [l,r]; ring

lemma finalSum (u v : ℝ) :
    ∑ a, f.dim a ^ 2 * (u - v * log (f.dim a)) = Z f * u - v * H f := by
  unfold Z H
  rw [sum_mul,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intros; ring

lemma sumThree (t : ℝ) :
    ∑ a, ∑ b, ∑ c, (f.mult a b (f.dual c):ℝ) *
      (f.dim a * f.dim b * f.dim c * (t - log (f.dim a) - log (f.dim b) - log (f.dim c))) =
      Z f ^ 2 * t - 3 * Z f * H f := by
  trans ∑ a, f.dim a ^ 2 * ((Z f * t - 2 * H f) - Z f * log (f.dim a))
  · refine sum_congr rfl fun a _ => ?_
    trans f.dim a * (∑ b, ∑ c, w f a b c *
      (t - log (f.dim a) - 1 * log (f.dim b) - 1 * log (f.dim c)))
    · simp only [mul_sum]
      refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
      unfold w
      ring
    · rw [innerSum]; ring
  · rw [finalSum]; ring

lemma twoPairs (a b : A) (u : ℝ) :
    ∑ c, ∑ d, ∑ x, ((f.mult a b x:ℝ) * (f.mult x c (f.dual d):ℝ)) *
      (f.dim a * f.dim b * f.dim c * f.dim d * (u - log (f.dim c) - log (f.dim d))) =
    f.dim a ^ 2 * f.dim b ^ 2 * (Z f * u - 2 * H f) := by
  conv_lhs =>
    arg 2; ext c; rw [sum_comm]
  rw [sum_comm]
  trans ∑ x, (f.mult a b x:ℝ) * f.dim x * (f.dim a * f.dim b * (Z f * u - 2 * H f))
  · refine sum_congr rfl fun x _ => ?_
    trans ((f.mult a b x:ℝ) * f.dim a * f.dim b) *
      (∑ c, ∑ d, w f x c d * (u - 1 * log (f.dim c) - 1 * log (f.dim d)))
    · simp only [mul_sum]
      refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
      unfold w
      ring
    · rw [innerSum]; ring
  · rw [← sum_mul,f.dim_character]; ring

lemma sumFour (t : ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ x, ((f.mult a b x:ℝ) * (f.mult x c (f.dual d):ℝ)) *
      (f.dim a * f.dim b * f.dim c * f.dim d *
        (t - log (f.dim a) - log (f.dim b) - log (f.dim c) - log (f.dim d))) =
      Z f ^ 3 * t - 4 * Z f ^ 2 * H f := by
  simp_rw [twoPairs]
  trans ∑ a, f.dim a ^ 2 * ((Z f ^ 2 * t - 3 * Z f * H f) - Z f ^ 2 * log (f.dim a))
  · refine sum_congr rfl fun a _ => ?_
    trans f.dim a ^ 2 * (∑ b, f.dim b ^ 2 *
      ((Z f * (t - log (f.dim a)) - 2 * H f) - Z f * log (f.dim b)))
    · rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      ring
    · rw [finalSum]; ring
  · rw [finalSum]; ring

lemma pos : 0 < totalDimension f.dim := by
  apply Real.sqrt_pos.mpr
  exact sum_pos (fun i _ => pow_pos (f.dim_pos i) _) ⟨f.vacuum, mem_univ _⟩

lemma sqD : totalDimension f.dim ^ 2 = Z f :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

lemma three :
    log 2 * vnEntropy (threeDensity f) =
      (Z f ^ 2 * (4 * log (totalDimension f.dim)) - 3 * Z f * H f) /
        totalDimension f.dim ^ 4 := by
  have hp := pos f
  unfold threeDensity
  rw [entropy _ (by
    intro i
    exact div_nonneg (mul_nonneg (mul_nonneg (f.dim_pos _).le (f.dim_pos _).le)
      (f.dim_pos _).le) (by positivity)),← sumThree]
  simp only [Finset.sum_div]
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun c _ => ?_
  simp only [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold vacuumMultiplicityThree
  have ha := f.dim_pos a
  have hb := f.dim_pos b
  have hc := f.dim_pos c
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) hc.ne',
    log_mul ha.ne' hb.ne',log_pow]
  push_cast
  ring

lemma four :
    log 2 * vnEntropy (fourDensity f) =
      (Z f ^ 3 * (6 * log (totalDimension f.dim)) - 4 * Z f ^ 2 * H f) /
        totalDimension f.dim ^ 6 := by
  have hp := pos f
  unfold fourDensity
  rw [entropy _ (by
    intro i
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (f.dim_pos _).le
      (f.dim_pos _).le) (f.dim_pos _).le) (f.dim_pos _).le) (by positivity)),← sumFour]
  simp only [Finset.sum_div]
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun x _ => ?_
  simp only [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
  have ha := f.dim_pos a
  have hb := f.dim_pos b
  have hc := f.dim_pos c
  have hd := f.dim_pos d
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) hd.ne',
    log_mul (by positivity) hc.ne',log_mul ha.ne' hb.ne',log_pow]
  push_cast
  ring

end Charge
namespace Charge
open Matrix Finset Real
open scoped ComplexOrder
variable (f : FusionData A)
set_option maxHeartbeats 1600000
lemma punct (a : A) : punctureProbability f a = f.dim a ^ 2 / totalDimension f.dim ^ 2 := by
  simp [punctureProbability,vacuumCycle,Complex.normSq_apply,sq]

lemma mean : meanLogDimension f = H f / totalDimension f.dim ^ 2 := by
  unfold meanLogDimension H
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro a _
  rw [punct]; ring

lemma stateThree : IsDensityMatrix (threeDensity f) := by
  have hp := pos f
  unfold threeDensity
  refine ⟨PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr ?_),?_⟩
  · exact div_nonneg (mul_nonneg (mul_nonneg (f.dim_pos _).le (f.dim_pos _).le)
      (f.dim_pos _).le) (by positivity)
  rw [trace_diagonal,← Complex.ofReal_sum,← Complex.ofReal_one]
  apply congrArg Complex.ofReal
  trans ((Z f ^ 2 * 1 - 3 * Z f ^ 1 * H f) -
    (Z f ^ 2 * 0 - 3 * Z f ^ 1 * H f)) / totalDimension f.dim ^ 4
  · simp only [pow_one]
    rw [← sumThree,← sumThree]
    simp only [← sum_sub_distrib]
    simp only [Finset.sum_div]
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun c _ => ?_
    simp only [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold vacuumMultiplicityThree
    ring
  · rw [← sqD]
    field_simp
    ring

lemma stateFour : IsDensityMatrix (fourDensity f) := by
  have hp := pos f
  unfold fourDensity
  refine ⟨PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr ?_),?_⟩
  · exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (f.dim_pos _).le
      (f.dim_pos _).le) (f.dim_pos _).le) (f.dim_pos _).le) (by positivity)
  rw [trace_diagonal,← Complex.ofReal_sum,← Complex.ofReal_one]
  apply congrArg Complex.ofReal
  trans ((Z f ^ 3 * 1 - 4 * Z f ^ 2 * H f) -
    (Z f ^ 3 * 0 - 4 * Z f ^ 2 * H f)) / totalDimension f.dim ^ 6
  · rw [← sumFour,← sumFour]
    simp only [← sum_sub_distrib]
    simp only [Finset.sum_div]
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun d _ => ?_
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun x _ => ?_
    simp only [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
    ring
  · rw [← sqD]
    field_simp
    ring

end Charge

theorem solution (f : FusionData A) :
    QAlgorithms.IsDensityMatrix (threeDensity f) ∧
    QAlgorithms.IsDensityMatrix (fourDensity f) ∧
    (Real.log 2 * QAlgorithms.vnEntropy (threeDensity f)) = 4 * Real.log (totalDimension f.dim) - 3 * meanLogDimension f ∧
    (Real.log 2 * QAlgorithms.vnEntropy (fourDensity f)) = 6 * Real.log (totalDimension f.dim) - 4 * meanLogDimension f := by
  have hp := Charge.pos f
  refine ⟨Charge.stateThree f, Charge.stateFour f, ?_, ?_⟩
  · rw [Charge.three,Charge.mean,← Charge.sqD]
    field_simp
  · rw [Charge.four,Charge.mean,← Charge.sqD]
    field_simp

end

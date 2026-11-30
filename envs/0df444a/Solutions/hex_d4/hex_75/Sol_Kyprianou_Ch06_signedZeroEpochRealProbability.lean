-- Prove2me | solution 1 for Kyprianou.Ch06.signedZeroEpochRealProbability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:02:40.439131+00:00
-- url     : https://prove2.me/submissions/163984f4-b6e4-4bc6-9187-499544e4fc7e

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Exponential
open MeasureTheory Set Filter Function Classical
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

/-- Recover the zero-epoch atom from a signed logarithmic probability
generating function by taking the generating argument down to zero. -/
private theorem localNorm {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (K : Omega → Nat) (hK : Measurable K)
    (q : Real) (hq : 0 ≤ q) (hq1 : q < 1)
    (a : Nat → Real) (ha : ∀ n, 0 ≤ a n ∧ a n ≤ 1)
    (hLog : ∀ s : Real, 0<s → s≤1 →
      (∫ w, (↑(s^K w):Complex) ∂P) =
        Complex.exp (-(∑' n : Nat, (↑(q^(n+1)/(n+1:Real)*a n*(1-s^(n+1))):Complex)))) :
    (↑(P {w | K w=0}).toReal : Complex) =
      Complex.exp (-(∑' n : Nat, (↑(q^(n+1)/(n+1:Real)*a n):Complex))) := by
  let r (j : Nat) : Real := 1/((j:Real)+1)
  have hr (j : Nat) : 0<r j := by dsimp [r]; positivity
  have hr1 (j : Nat) : r j≤1 := by
    dsimp [r]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := Real) j])
  have hrlim : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := Real))
  let A : Set Omega := {w | K w=0}
  have hA : MeasurableSet A := hK (measurableSet_singleton 0)
  let f (j : Nat) (w : Omega) : Complex := ↑(r j ^ K w)
  let g : Omega → Complex := A.indicator (fun _ => 1)
  have hl := tendsto_integral_of_dominated_convergence (μ := P) (F := f) (f := g)
    (fun _ => (1:Real))
    (fun j => ((measurable_of_countable (fun k : Nat => (↑(r j^k):Complex))).comp hK).aestronglyMeasurable)
    (integrable_const _) (fun j => Eventually.of_forall fun w => by
      dsimp [f]
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hr j).le _)]
      exact pow_le_one₀ (hr j).le (hr1 j))
    (Eventually.of_forall fun w => by
      by_cases hk : K w=0
      · simp [f,g,A,hk]
      · have he := (Complex.continuous_ofReal.continuousAt.tendsto.comp hrlim).pow (K w)
        simpa [f,g,A,hk,Function.comp_def,Complex.ofReal_pow,zero_pow hk] using he)
  have hg : (∫ w, g w ∂P) = (↑(P A).toReal : Complex) := by
    rw [show g=A.indicator (fun _ => (1:Complex)) from rfl,integral_indicator hA,integral_const]
    simp [measureReal_def,Measure.restrict_apply,Complex.real_smul]
  rw [hg] at hl
  let b (n : Nat) := q^(n+1)/(n+1:Real)*a n
  have hb (n : Nat) : 0≤b n := mul_nonneg (div_nonneg (pow_nonneg hq _) (by positivity)) (ha n).1
  have hbs (n : Nat) : b n≤q^n := by
    dsimp [b]
    calc
      _ ≤ q^(n+1)/(n+1:Real)*1 :=
        mul_le_mul_of_nonneg_left (ha n).2 (div_nonneg (pow_nonneg hq _) (by positivity))
      _ ≤ q^(n+1) := by rw [mul_one]; exact div_le_self (pow_nonneg hq _) (by linarith [Nat.cast_nonneg (α := Real) n])
      _ ≤ q^n := by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq _) hq1.le
  have hs : Summable b := Summable.of_nonneg_of_le hb hbs (summable_geometric_of_lt_one hq hq1)
  have hlim : Tendsto (fun j => ∑' n : Nat, (↑(b n*(1-r j^(n+1))):Complex)) atTop
      (𝓝 (∑' n : Nat, (↑(b n):Complex))) := by
    apply tendsto_tsum_of_dominated_convergence hs
    · intro n
      have hh := (tendsto_const_nhds (x := b n)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (hrlim.pow (n+1)))
      have he := Complex.continuous_ofReal.continuousAt.tendsto.comp hh
      simpa [Function.comp_def] using he
    · filter_upwards [] with j n
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
        (mul_nonneg (hb n) (sub_nonneg.mpr (pow_le_one₀ (hr j).le (hr1 j))))]
      exact mul_le_of_le_one_right (hb n) (by linarith [pow_nonneg (hr j).le (n+1)])
  have hexp := Complex.continuous_exp.continuousAt.tendsto.comp hlim.neg
  have hh : (fun j => ∫ w, f j w ∂P) =
      fun j => Complex.exp (-(∑' n : Nat, (↑(b n*(1-r j^(n+1))):Complex))) := by
    funext j
    exact hLog (r j) (hr j) (hr1 j)
  rw [hh] at hl
  exact tendsto_nhds_unique hl (by simpa [Function.comp_def,b] using hexp)

/-- Real zero-epoch probability from the strict or weak signed logarithm. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (K : Omega → Nat) (hK : Measurable K)
    (S : Nat → Omega → Real) (hS : ∀ n, Measurable (S n))
    (B : Set Real) (hB : MeasurableSet B)
    (q : Real) (hq : 0 ≤ q) (hq1 : q < 1)
    (hLog : ∀ s : Real, 0<s → s≤1 →
      (∫ w, (↑(s^K w):Complex) ∂P) =
        Complex.exp (-∑' n : Nat, (↑(q^(n+1)/(n+1:Real)):Complex) *
          (∫ w, if S (n+1) w∈B then 1-(↑(s^(n+1)):Complex) else 0 ∂P))) :
    (P {w | K w=0}).toReal =
      Real.exp (-(∑' n : Nat, q^(n+1)/(n+1:Real)*(P {w | S (n+1) w∈B}).toReal)) := by
  let a (n : Nat) := (P {w | S (n+1) w∈B}).toReal
  have ha (n : Nat) : 0≤a n ∧ a n≤1 := ⟨ENNReal.toReal_nonneg,by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one⟩
  have hL (s : Real) (hs : 0<s) (hs1 : s≤1) :
      (∫ w, (↑(s^K w):Complex) ∂P) =
        Complex.exp (-(∑' n : Nat, (↑(q^(n+1)/(n+1:Real)*a n*(1-s^(n+1))):Complex))) := by
    rw [hLog s hs hs1]
    congr 2
    apply tsum_congr
    intro n
    let A := {w | S (n+1) w∈B}
    have hA : MeasurableSet A := hS (n+1) hB
    rw [show (fun w => if S (n+1) w∈B then 1-(↑(s^(n+1)):Complex) else 0) =
        A.indicator (fun _ => 1-(↑(s^(n+1)):Complex)) from rfl,integral_indicator hA,integral_const]
    simp only [measureReal_def,Measure.restrict_apply,MeasurableSet.univ,univ_inter,Complex.real_smul,a,A]
    push_cast
    ring
  have h := localNorm P K hK q hq hq1 a ha hL
  have hsum : Summable (fun n : Nat => q^(n+1)/(n+1:Real)*a n) := by
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (div_nonneg (pow_nonneg hq _) (by positivity)) (ha n).1) _ (summable_geometric_of_lt_one hq hq1)
    intro n
    calc
      _ ≤ q^(n+1)/(n+1:Real)*1 := mul_le_mul_of_nonneg_left (ha n).2 (div_nonneg (pow_nonneg hq _) (by positivity))
      _ ≤ q^(n+1) := by rw [mul_one]; exact div_le_self (pow_nonneg hq _) (by linarith [Nat.cast_nonneg (α := Real) n])
      _ ≤ q^n := by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq _) hq1.le
  rw [← Complex.ofReal_tsum,← Complex.ofReal_neg,← Complex.ofReal_exp] at h
  exact Complex.ofReal_injective h

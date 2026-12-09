-- Prove2me | solution 1 for DPVerify.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-09T04:06:08.67256+00:00
-- url     : https://prove2.me/submissions/2ffee6b5-b20e-4eea-92d9-4502a285b854

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Definitions.hex_02.hex_21.Def_DPVerify_MaxInfoLE
import Definitions.hex_61.hex_bc.Def_DPVerify_RandAlg
import Definitions.hex_4d.hex_51.Def_DPVerify_IsDPAlg

set_option autoImplicit false

/- Clipped privacy loss gives explicit rho0 = 1/4 and K = 3.
    Finite likelihood trees are lifted by normalized finite cells and
    approximation in the sum of the joint and product measures. -/

/- DPClippedLoss -/
namespace DPBridge

noncomputable def clippedLog (ε r : ℝ) : ℝ :=
  if r ≤ Real.exp (-2*ε) then -2*ε else min (2*ε) (Real.log r)

theorem clippedLog_bounds {ε r : ℝ} (he : 0 ≤ ε) :
    -2*ε ≤ clippedLog ε r ∧ clippedLog ε r ≤ 2*ε := by
  unfold clippedLog
  split_ifs with h
  · constructor <;> linarith
  · have hh := Real.log_le_log (Real.exp_pos _) (le_of_not_ge h)
    rw [Real.log_exp] at hh
    exact ⟨le_min (by linarith) hh, min_le_left _ _⟩

private theorem local_entropy {ε r : ℝ} (he : 0 ≤ ε) (hs : ε ≤ 1/2)
    (hl : Real.exp (-2*ε) ≤ r) (hu : r ≤ Real.exp (2*ε)) :
    r * Real.log r - (r - 1) ≤ 16 * ε^2 := by
  have hp := lt_of_lt_of_le (Real.exp_pos _) hl
  have hi : |r - 1| ≤ 4*ε := by
    have hu' := Real.abs_exp_sub_one_le (x:=2*ε) (by rw [abs_of_nonneg (by positivity)]; linarith)
    have hl' := Real.abs_exp_sub_one_le (x:=-2*ε) (by rw [abs_of_nonpos (by linarith)]; linarith)
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*ε)] at hu'
    rw [abs_of_nonpos (by linarith : -2*ε ≤ 0)] at hl'
    have h1 := (abs_le.mp hl').1
    have h2 := (abs_le.mp hu').2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hiSq : (r-1)^2 ≤ (4*ε)^2 := by
    rw [← sq_abs (r-1)]
    exact pow_le_pow_left₀ (abs_nonneg _) hi _
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hp.le
  nlinarith only [h, hiSq]

theorem clippedLog_drift {ε r : ℝ} (he : 0 ≤ ε) (hs : ε ≤ 1/2) (hr : 0 ≤ r) :
    r * clippedLog ε r - (r - 1) ≤
      16 * ε^2 + 2 * max (Real.exp (-ε) - r) 0 := by
  unfold clippedLog
  by_cases hl : r ≤ Real.exp (-2*ε)
  · rw [if_pos hl, max_eq_left (sub_nonneg.mpr (hl.trans (Real.exp_le_exp.mpr (by linarith))))]
    have h := local_entropy he hs le_rfl (Real.exp_le_exp.mpr (by linarith : -2*ε ≤ 2*ε))
    rw [Real.log_exp] at h
    have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ 1 - 2*ε by linarith)
    have hd := Real.exp_le_exp.mpr (show -2*ε ≤ -ε by linarith)
    nlinarith only [h, hm, hd]
  · rw [if_neg hl]
    by_cases hu : r ≤ Real.exp (2*ε)
    · have hp := lt_of_lt_of_le (Real.exp_pos _) (le_of_not_ge hl)
      have hd := Real.log_le_log hp hu
      rw [Real.log_exp] at hd
      rw [min_eq_right hd]
      have h := local_entropy he hs (le_of_not_ge hl) hu
      have hh := le_max_right (Real.exp (-ε) - r) (0:ℝ)
      linarith
    · have hd := Real.log_le_log (Real.exp_pos _) (le_of_not_ge hu)
      rw [Real.log_exp] at hd
      rw [min_eq_left hd]
      have hh := local_entropy he hs (Real.exp_le_exp.mpr (by linarith : -2*ε ≤ 2*ε)) le_rfl
      rw [Real.log_exp] at hh
      have hm := mul_le_mul_of_nonneg_left (le_of_not_ge hu) (show 0 ≤ 1 - 2*ε by linarith)
      have hh' := le_max_right (Real.exp (-ε) - r) (0:ℝ)
      nlinarith only [hh, hm, hh']

theorem upper_clip_charge {ε r : ℝ} (he : 0 ≤ ε) (hs : ε ≤ 1)
    (h : Real.exp (2*ε) ≤ r) :
    ε/2*r ≤ max (r-Real.exp ε) 0 := by
  have hm : Real.exp ε ≤ Real.exp (2*ε) := Real.exp_le_exp.mpr (by linarith)
  rw [max_eq_left (sub_nonneg.mpr (hm.trans h))]
  have he1 : 1 + ε ≤ Real.exp ε := by
    have hlog := Real.log_le_sub_one_of_pos (Real.exp_pos ε)
    rw [Real.log_exp] at hlog
    linarith
  have he2 : (1-ε/2)*(1+ε) ≥ 1 := by
    nlinarith [mul_nonneg he (sub_nonneg.mpr hs)]
  have he3 := mul_le_mul_of_nonneg_left he1 (show 0 ≤ 1-ε/2 by linarith)
  have he4 := mul_le_mul_of_nonneg_right (he2.trans he3) (Real.exp_nonneg ε)
  have he5 := mul_le_mul_of_nonneg_left h (show 0 ≤ 1-ε/2 by linarith)
  rw [show 2*ε = ε + ε by ring, Real.exp_add] at he5
  linarith

end DPBridge

/- DPHockey -/
open scoped BigOperators
namespace DPBridge

/-- Finite approximate privacy, in a form that counts the total excess
above the multiplicative guarantee. -/
def RowDP {Y : Type} (p q : Y → ℝ) (M δ : ℝ) : Prop :=
  ∀ s : Finset Y, (∑ y ∈ s, p y) ≤ M*(∑ y ∈ s, q y)+δ

theorem RowDP.hockey {Y : Type} [Fintype Y] (p q : Y → ℝ) (M δ : ℝ)
    (h : RowDP p q M δ) :
    ∑ y, max (p y - M*q y) 0 ≤ δ := by
  classical
  let S : Finset Y := Finset.univ.filter (fun y => 0 ≤ p y - M*q y)
  have he : (∑ y, max (p y-M*q y) 0) = ∑ y ∈ S, (p y-M*q y) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    split_ifs with h
    · exact max_eq_left h
    · exact max_eq_right (le_of_not_ge h)
  rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith [h S]

theorem RowDP.reverse_deficit {Y : Type} [Fintype Y] (p q : Y → ℝ) (ε δ : ℝ)
    (h : RowDP q p (Real.exp ε) δ) :
    ∑ y, max (Real.exp (-ε)*q y - p y) 0 ≤ Real.exp (-ε)*δ := by
  have hh := mul_le_mul_of_nonneg_left (RowDP.hockey q p (Real.exp ε) δ h) (Real.exp_nonneg (-ε))
  have hunit : Real.exp (-ε)*Real.exp ε = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [Finset.mul_sum] at hh
  calc
    (∑ y, max (Real.exp (-ε)*q y - p y) 0) =
        ∑ y, Real.exp (-ε)*max (q y - Real.exp ε*p y) 0 := by
      apply Finset.sum_congr rfl
      intro y _
      rw [mul_max_of_nonneg _ _ (Real.exp_nonneg _), mul_zero, mul_sub, ← mul_assoc, hunit, one_mul]
    _ ≤ _ := hh


theorem RowDP.right_average {X Y : Type} [Fintype X] (q : X → Y → ℝ)
    (p : Y → ℝ) (w : X → ℝ) (M δ : ℝ)
    (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1)
    (h : ∀ x, RowDP p (q x) M δ) :
    RowDP p (fun y => ∑ x, w x*q x y) M δ := by
  intro S
  have hc : ∑ x, w x*(∑ y ∈ S, p y) ≤
      ∑ x, w x*(M*(∑ y ∈ S, q x y)+δ) :=
    Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x S) (hw x))
  rw [← Finset.sum_mul, h1, one_mul] at hc
  simp only [mul_add, Finset.sum_add_distrib] at hc
  rw [← Finset.sum_mul, h1, one_mul] at hc
  convert hc using 2
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum]
  ring

theorem RowDP.left_average {X Y : Type} [Fintype X] (p : X → Y → ℝ)
    (q : Y → ℝ) (w : X → ℝ) (M δ : ℝ)
    (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1)
    (h : ∀ x, RowDP (p x) q M δ) :
    RowDP (fun y => ∑ x, w x*p x y) q M δ := by
  intro S
  rw [Finset.sum_comm]
  calc
    _ = ∑ x, w x*(∑ y ∈ S, p x y) := by
      simp only [Finset.mul_sum]
    _ ≤ ∑ x, w x*(M*(∑ y ∈ S, q y)+δ) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x S) (hw x)
    _ = _ := by rw [← Finset.sum_mul, h1, one_mul]

end DPBridge

/- DPFiniteTree -/
open scoped BigOperators
namespace DPBridge

variable {X : Type} [Fintype X]

def child {n : ℕ} (b : (Fin (n+1) → X) → ℝ) (x : X) (s : Fin n → X) : ℝ :=
  b (Fin.cons x s)

noncomputable def avg (w : X → ℝ) :
    {n : ℕ} → ((Fin n → X) → ℝ) → ℝ
  | 0, b => b Fin.elim0
  | _+1, b => ∑ x, w x * avg w (child b x)

theorem avg_nonneg (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    {n : ℕ} → ∀ (b : (Fin n → X) → ℝ), (∀ s, 0 ≤ b s) → 0 ≤ avg w b
  | 0, b, hb => hb _
  | _+1, b, hb => Finset.sum_nonneg fun x _ =>
      mul_nonneg (hw x) (avg_nonneg w hw (child b x) fun _ => hb _)

def Step (X : Type) := ∀ n : ℕ, ((Fin (n+1) → X) → ℝ) → X → ℝ

noncomputable def pathSum (g : Step X) :
    {n : ℕ} → ((Fin n → X) → ℝ) → (Fin n → X) → ℝ
  | 0, _, _ => 0
  | _+1, b, s => g _ b (s 0) + pathSum g (child b (s 0)) (Fin.tail s)

lemma path_cons {n : ℕ} (g : Step X) (b : (Fin (n+1) → X) → ℝ)
    (x : X) (s : Fin n → X) :
    pathSum g b (Fin.cons x s) = g n b x + pathSum g (child b x) s := by
  simp [pathSum]

noncomputable def weight (w : X → ℝ) :
    {n : ℕ} → (Fin n → X) → ℝ
  | 0, _ => 1
  | _+1, s => w (s 0) * weight w (Fin.tail s)

theorem sum_cons {n : ℕ} (f : (Fin (n+1) → X) → ℝ) :
    ∑ s, f s = ∑ x, ∑ s : Fin n → X, f (Fin.cons x s) := by
  let e : (Fin (n+1) → X) ≃ X × (Fin n → X) :=
    { toFun := fun s => (s 0, Fin.tail s)
      invFun := fun u => Fin.cons u.1 u.2
      left_inv := Fin.cons_self_tail
      right_inv := by
        intro u
        simp }
  calc
    ∑ s, f s = ∑ u : X × (Fin n → X), f (Fin.cons u.1 u.2) :=
      Fintype.sum_equiv e _ _ (fun s => (congrArg f (Fin.cons_self_tail s)).symm)
    _ = _ := by rw [Fintype.sum_prod_type]


theorem avg_as_sum (w : X → ℝ) :
    {n : ℕ} → ∀ b : (Fin n → X) → ℝ, avg w b = ∑ s, weight w s * b s
  | 0, b => by
      have aux : ∀ s : Fin 0 → X, s = Fin.elim0 := fun s => Subsingleton.elim _ _
      simp [avg, weight, aux]
  | _+1, b => by
      rw [avg, sum_cons]
      apply Finset.sum_congr rfl
      intro x _
      rw [avg_as_sum w (child b x), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      simp [weight, child, mul_assoc]

/-- Compose a conditional exponential bound along a finite tree.
Each node may depend on the complete fixed observation. -/
theorem path_mgf (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (g : Step X) (t a : ℝ)
    (row : ∀ n (b : (Fin (n+1) → X) → ℝ), (∀ s, 0 ≤ b s) →
      (∑ x, w x * (avg w (child b x) * Real.exp (t*g n b x))) ≤
        avg w b * Real.exp a) :
    {n : ℕ} → ∀ b : (Fin n → X) → ℝ, (∀ s, 0 ≤ b s) →
      (∑ s, weight w s * (b s * Real.exp (t*pathSum g b s))) ≤
        avg w b * Real.exp (n*a)
  | 0, b, hb => by
      rw [← avg_as_sum]
      simp [avg, pathSum]
  | n+1, b, hb => by
      have H : ∀ x, (∑ s, weight w (Fin.cons x s) *
              (b (Fin.cons x s) * Real.exp (t*pathSum g b (Fin.cons x s)))) ≤
            (w x * (avg w (child b x) * Real.exp (t*g n b x))) *
              Real.exp (n*a) := by
        intro x
        have hI := path_mgf w hw g t a row (child b x) (fun s => hb _)
        have hW : 0 ≤ w x * Real.exp (t*g n b x) :=
          mul_nonneg (hw x) (Real.exp_nonneg _)
        calc
          _ = (w x * Real.exp (t*g n b x)) *
              (∑ s, weight w s *
                (child b x s * Real.exp (t*pathSum g (child b x) s))) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro s _
            rw [path_cons, mul_add, Real.exp_add]
            simp [weight, child]
            ring
          _ ≤ (w x * Real.exp (t*g n b x)) * (avg w (child b x) * Real.exp (n*a)) :=
            mul_le_mul_of_nonneg_left hI hW
          _ = _ := by ring
      rw [sum_cons]
      calc
        _ ≤ ∑ x, (w x * (avg w (child b x) * Real.exp (t*g n b x))) *
            Real.exp (n*a) := Finset.sum_le_sum (fun x _ => H x)
        _ = (∑ x, w x * (avg w (child b x) * Real.exp (t*g n b x))) *
            Real.exp (n*a) := (Finset.sum_mul ..).symm
        _ ≤ (avg w b * Real.exp a) * Real.exp (n*a) :=
          mul_le_mul_of_nonneg_right (row n b hb) (Real.exp_nonneg _)
        _ = _ := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          push_cast
          ring


end DPBridge

/- DPPathBudget -/
open scoped BigOperators
namespace DPBridge

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Compose a bound on the total expected charge of each step. -/
theorem path_budget (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1)
    (g : Y → Step X) (d : ℝ) (ok : ∀ n : ℕ, ((Fin n → X) → Y → ℝ) → Prop)
    (stable : ∀ n (b : (Fin (n+1) → X) → Y → ℝ), ok (n+1) b →
      ∀ x, ok n (fun s y => b (Fin.cons x s) y))
    (row : ∀ n (b : (Fin (n+1) → X) → Y → ℝ), ok (n+1) b →
      (∑ x, w x*(∑ y, avg w (child (fun s => b s y) x) * g y n (fun s => b s y) x)) ≤ d) :
    {n : ℕ} → ∀ b : (Fin n → X) → Y → ℝ, ok n b →
      (∑ s, weight w s * (∑ y, b s y * pathSum (g y) (fun s => b s y) s)) ≤ n*d
  | 0, b, _ => by simp [pathSum]
  | n+1, b, hb => by
      have hsplit (x : X) :
          (∑ s, weight w (Fin.cons x s) *
              (∑ y, b (Fin.cons x s) y * pathSum (g y) (fun p => b p y) (Fin.cons x s))) =
            w x * ((∑ y, avg w (child (fun p => b p y) x)*g y n (fun p => b p y) x) +
              (∑ s, weight w s * (∑ y, b (Fin.cons x s) y *
                pathSum (g y) (child (fun p => b p y) x) s))) := by
        simp only [path_cons, weight, Fin.cons_zero, Fin.tail_cons, mul_add,
          Finset.sum_add_distrib, mul_assoc]
        repeat rw [← Finset.mul_sum]
        congr 2
        simp_rw [Finset.mul_sum, avg_as_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y _
        apply Finset.sum_congr rfl
        intro s _
        change weight w s * (b (Fin.cons x s) y * g y n (fun p => b p y) x) =
          weight w s * b (Fin.cons x s) y * g y n (fun p => b p y) x
        ring
      rw [sum_cons]
      simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
      have htail : (∑ x, w x * (∑ s, weight w s * (∑ y, b (Fin.cons x s) y *
              pathSum (g y) (child (fun p => b p y) x) s))) ≤ n*d := by
        calc
          _ ≤ ∑ x, w x*(n*d) := by
            refine Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left ?_ (hw x))
            exact path_budget w hw h1 g d ok stable row
              (fun s y => b (Fin.cons x s) y) (stable n b hb x)
          _ = _ := by rw [← Finset.sum_mul, h1, one_mul]
      have h := row n b hb
      push_cast
      linarith

end DPBridge

/- DPRowMGF -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace DPBridge

/-- Finite Hoeffding lemma in weighted-sum form, with no PMF imports. -/
theorem finite_row_mgf {X : Type} [Fintype X] (q z : X → ℝ) (ε t : ℝ)
    (hq : ∀ x, 0 ≤ q x) (h1 : ∑ x, q x = 1) (he : 0 ≤ ε)
    (hz : ∀ x, -2*ε ≤ z x ∧ z x ≤ 2*ε) :
    ∑ x, q x * Real.exp (t*(z x - ∑ i, q i*z i)) ≤
      Real.exp (2*ε^2*t^2) := by
  letI : MeasurableSpace X := ⊤
  letI : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  let μ : Measure X := ∑ x, ENNReal.ofReal (q x) • Measure.dirac x
  haveI : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [show μ = ∑ x, ENNReal.ofReal (q x) • Measure.dirac x from rfl, Measure.finsetSum_apply]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hq x), h1, ENNReal.ofReal_one]
  have hi (f : X → ℝ) : ∫ s, f s ∂μ = ∑ s, q s * f s := by
    change ∫ s, f s ∂(∑ x, ENNReal.ofReal (q x) • Measure.dirac x) = _
    rw [integral_finsetSum_measure]
    · simp [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal, hq]
    · intro x _
      exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hm : Measurable z := fun _ _ => trivial
  have hh := (hasSubgaussianMGF_of_mem_Icc (μ := μ) hm.aemeasurable
    (ae_of_all μ hz)).mgf_le t
  unfold mgf at hh
  rw [hi, hi] at hh
  have hb : (0:ℝ) ≤ 2*ε - -2*ε := by linarith
  convert hh using 1
  norm_num [Real.nnnorm_of_nonneg hb, abs_of_nonneg he]
  rw [abs_of_nonneg (show 0 ≤ 2*ε + 2*ε by positivity)]
  ring

end DPBridge

/- DPTreePrivacy -/
open scoped BigOperators
namespace DPBridge

variable {X Y : Type} [Fintype X]

theorem weight_nonneg (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    {n : ℕ} → ∀ s : Fin n → X, 0 ≤ weight w s
  | 0, _ => zero_le_one
  | _+1, s => mul_nonneg (hw _) (weight_nonneg w hw (Fin.tail s))

theorem avg_const (w : X → ℝ) (hw : ∑ x, w x = 1) (c : ℝ) :
    ∀ n : ℕ, avg w (fun _ : Fin n → X => c) = c
  | 0 => rfl
  | n+1 => by
      rw [avg]
      change ∑ x, w x * avg w (fun _ : Fin n → X => c) = c
      rw [avg_const w hw c n, ← Finset.sum_mul, hw, one_mul]

theorem weight_sum (w : X → ℝ) (hw : ∑ x, w x = 1) (n : ℕ) :
    ∑ s : Fin n → X, weight w s = 1 := by
  simpa only [avg_as_sum,mul_one] using avg_const w hw 1 n

def PrivateTree (M δ : ℝ) (n : ℕ) (b : (Fin n → X) → Y → ℝ) : Prop :=
  ∀ s t j, (∀ i : Fin n, i ≠ j → s i = t i) → RowDP (b s) (b t) M δ

theorem private_child {M δ : ℝ} {n : ℕ} {b : (Fin (n+1) → X) → Y → ℝ}
    (h : PrivateTree M δ (n+1) b) (x : X) :
    PrivateTree M δ n (fun s y => b (Fin.cons x s) y) := by
  intro s t j hs
  apply h _ _ j.succ
  intro i hi
  cases i using Fin.cases with
  | zero => simp
  | succ u =>
    simp only [Fin.cons_succ]
    exact hs u (fun eq => hi (congrArg Fin.succ eq))

/-- If changing one coordinate is private, then any two possible values of
the next letter have private output laws while the suffix is averaged. -/
theorem child_pair_dp (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1)
    {M δ : ℝ} {n : ℕ} {b : (Fin (n+1) → X) → Y → ℝ}
    (h : PrivateTree M δ (n+1) b) (x x' : X) :
    RowDP (fun y => avg w (child (fun p => b p y) x))
      (fun y => avg w (child (fun p => b p y) x')) M δ := by
  simp only [avg_as_sum, child]
  intro S
  rw [Finset.sum_comm, Finset.sum_comm (s:=S)]
  simp_rw [← Finset.mul_sum]
  have hx (u : Fin n → X) : RowDP (b (Fin.cons x u)) (b (Fin.cons x' u)) M δ := by
    apply h _ _ 0
    intro i hi
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ j => simp
  calc
    _ ≤ ∑ u, weight w u * (M*(∑ y ∈ S, b (Fin.cons x' u) y)+δ) :=
      Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hx u S) (weight_nonneg w hw u))
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, weight_sum w h1, one_mul]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring

theorem child_average_dp (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1)
    {M δ : ℝ} {n : ℕ} {b : (Fin (n+1) → X) → Y → ℝ}
    (h : PrivateTree M δ (n+1) b) (x : X) :
    RowDP (fun y => avg w (child (fun p => b p y) x)) (fun y => avg w (fun p => b p y)) M δ ∧
    RowDP (fun y => avg w (fun p => b p y)) (fun y => avg w (child (fun p => b p y) x)) M δ := by
  simp only [avg.eq_2]
  exact ⟨RowDP.right_average _ _ w M δ hw h1 (child_pair_dp w hw h1 h x),
    RowDP.left_average _ _ w M δ hw h1 (fun t => child_pair_dp w hw h1 h t x)⟩

end DPBridge

/- DPConditional -/
open scoped BigOperators
namespace DPBridge

variable {X Y : Type} [Fintype X]

noncomputable def ratio (a d : ℝ) : ℝ := d/a
noncomputable def meanClip (w : X → ℝ) (ε a : ℝ) (d : X → ℝ) : ℝ :=
  ∑ x, w x * ratio a (d x) * clippedLog ε (ratio a (d x))
noncomputable def lowCharge (w : X → ℝ) (ε a : ℝ) (d : X → ℝ) : ℝ :=
  ∑ x, w x * max (Real.exp (-ε)-ratio a (d x)) 0
noncomputable def highCharge (ε a d : ℝ) : ℝ :=
  if Real.exp (2*ε) ≤ ratio a d then ε/2 else 0

theorem lowCharge_nonneg (w : X → ℝ) (hw : ∀ i, 0 ≤ w i) (ε a : ℝ) (d : X → ℝ) :
    0 ≤ lowCharge w ε a d :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (le_max_right _ _)

theorem highCharge_cases (ε a d : ℝ) :
    highCharge ε a d = 0 ∨ highCharge ε a d = ε/2 := by
  unfold highCharge
  split_ifs; exact Or.inr rfl; exact Or.inl rfl

theorem chance_sum (w d : X → ℝ) (a : ℝ)
    (ha : a ≠ 0) (hAD : a = ∑ x, w x*d x) :
    ∑ x, w x*ratio a (d x) = 1 := by
  simp only [ratio, ← mul_div_assoc, ← Finset.sum_div, ← hAD, div_self ha]

theorem meanClip_drift (w d : X → ℝ) (ε a : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, 0 ≤ d i) (h1 : ∑ i, w i = 1)
    (ha : 0 < a) (hAD : a = ∑ x, w x*d x) (he : 0 ≤ ε) (he1 : ε ≤ 1/2) :
    meanClip w ε a d ≤ 16*ε^2 + 2*lowCharge w ε a d := by
  have hh i := clippedLog_drift he he1 (show 0 ≤ ratio a (d i) from div_nonneg (hd i) ha.le)
  have hc := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hh i) (hw i))
  have hz : (∑ i, w i*(ratio a (d i) - 1)) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, chance_sum w d a ha.ne' hAD, h1, sub_self]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib] at hc hz
  have hL : (∑ i, w i * (2 * max (Real.exp (-ε)-ratio a (d i)) 0)) = 2*lowCharge w ε a d := by
    rw [lowCharge, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hL, ← Finset.sum_mul, h1, one_mul] at hc
  change _ ≤ _
  dsimp only [meanClip]
  simp_rw [← mul_assoc] at hc
  simp only [mul_one,h1] at hz
  have HC : (∑ x, w x*16*ε^2) = 16*ε^2 := by rw [← Finset.sum_mul, ← Finset.sum_mul,h1,one_mul]
  rw [HC] at hc
  linarith only [hc,hz]

theorem meanClip_mgf (w d : X → ℝ) (ε a t : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, 0 ≤ d i)
    (ha : 0 ≤ a) (hAD : a = ∑ x, w x*d x) (he : 0 ≤ ε) :
    ∑ x, w x*(d x*Real.exp (t*(clippedLog ε (ratio a (d x))-meanClip w ε a d))) ≤
      a*Real.exp (2*ε^2*t^2) := by
  by_cases hh : a = 0
  · have hn : ∀ i, 0 ≤ w i*d i := fun i => mul_nonneg (hw i) (hd i)
    have hZ : ∀ i, w i*d i = 0 :=
      fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp
        (hAD.symm.trans hh) i (Finset.mem_univ _)
    simp only [← mul_assoc, hZ,zero_mul,Finset.sum_const_zero,hh,le_refl]
  · have hp : 0 < a := lt_of_le_of_ne ha (Ne.symm hh)
    have hs := finite_row_mgf (fun i => w i*ratio a (d i)) (fun i => clippedLog ε (ratio a (d i)))
      ε t (fun i => mul_nonneg (hw i) (div_nonneg (hd i) ha)) (chance_sum w d a hh hAD) he
      (fun i => clippedLog_bounds he)
    have hS := mul_le_mul_of_nonneg_left hs ha
    rw [Finset.mul_sum] at hS
    refine le_trans (le_of_eq ?_) hS
    apply Finset.sum_congr rfl
    intro i _
    change w i * (d i * _) = a * (w i * (d i/a) * _)
    have hc : a*(d i/a)=d i := by rw [mul_comm,div_mul_cancel₀ _ hh]
    calc
      _ = w i * (a*(d i/a)*Real.exp (t*(clippedLog ε (ratio a (d i))-meanClip w ε a d))) := by rw [hc]
      _ = _ := by dsimp only [meanClip]; ring

/-- Multiply the conditional lower charge by the probability of reaching the row. -/
theorem scaled_lowCharge (w d : X → ℝ) (ε a : ℝ) (ha : 0 ≤ a) (hw : ∀ i, 0 ≤ w i) :
    a * lowCharge w ε a d ≤ ∑ x, w x * max (Real.exp (-ε)*a - d x) 0 := by
  by_cases hz : a = 0
  · rw [hz, zero_mul]
    -- Only nonnegative weights are needed in this degenerate row.
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (le_max_right _ _)
  · rw [lowCharge, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [mul_left_comm a, mul_max_of_nonneg _ _ ha, mul_sub, mul_zero,
      mul_comm a (Real.exp (-ε)), show a * ratio a (d x) = d x by unfold ratio; rw [mul_comm, div_mul_cancel₀ _ hz]]

/-- Multiply the clipping event charge by its branch probability. -/
theorem scaled_highCharge (ε a d : ℝ) (he : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ha : 0 ≤ a) :
    d * highCharge ε a d ≤ max (d-Real.exp ε*a) 0 := by
  unfold highCharge
  split_ifs with h
  · have hh : a ≠ 0 := by
      intro ee
      simp only [ee, ratio, div_zero] at h
      exact (not_le_of_gt (Real.exp_pos _)) h
    have hu := mul_le_mul_of_nonneg_left (upper_clip_charge he hε1 h) ha
    have hd : a*(d/a)=d := by rw [mul_comm, div_mul_cancel₀ _ hh]
    rw [mul_max_of_nonneg _ _ ha, mul_zero, mul_sub] at hu
    change a*(ε/2*(d/a)) ≤ max (a*(d/a)-a*Real.exp ε) 0 at hu
    rw [mul_left_comm a, hd, mul_comm a (Real.exp ε)] at hu
    simpa [mul_comm] using hu
  · simpa using (le_max_right (d-Real.exp ε*a) (0:ℝ))

end DPBridge

/- DPPathLikelihood -/
open scoped BigOperators
namespace DPBridge

variable {X : Type} [Fintype X]

noncomputable def high (w : X → ℝ) (ε : ℝ) : Step X :=
  fun _ b x => highCharge ε (avg w b) (avg w (child b x))
noncomputable def low (w : X → ℝ) (ε : ℝ) : Step X :=
  fun _ b _ => lowCharge w ε (avg w b) (fun x => avg w (child b x))
noncomputable def center (w : X → ℝ) (ε : ℝ) : Step X :=
  fun _ b x => clippedLog ε (ratio (avg w b) (avg w (child b x))) -
    meanClip w ε (avg w b) (fun u => avg w (child b u))

theorem path_low_nonneg (w : X → ℝ) (hw : ∀ i, 0 ≤ w i) (ε : ℝ) :
    {n : ℕ} → ∀ (b : (Fin n → X) → ℝ) (s : Fin n → X), 0 ≤ pathSum (low w ε) b s
  | 0, _, _ => le_rfl
  | _+1, b, s => add_nonneg (lowCharge_nonneg w hw _ _ _)
      (path_low_nonneg w hw ε (child b (s 0)) (Fin.tail s))

theorem path_high_cases (w : X → ℝ) (ε : ℝ) (he : 0 ≤ ε) :
    {n : ℕ} → ∀ (b : (Fin n → X) → ℝ) (s : Fin n → X),
      pathSum (high w ε) b s = 0 ∨ ε/2 ≤ pathSum (high w ε) b s
  | 0, _, _ => Or.inl rfl
  | _+1, b, s => by
      let z := highCharge ε (avg w b) (avg w (child b (s 0)))
      let v := pathSum (high w ε) (child b (s 0)) (Fin.tail s)
      change z+v = 0 ∨ ε/2 ≤ z+v
      have hh : z = 0 ∨ z = ε/2 := highCharge_cases _ _ _
      have hv : v = 0 ∨ ε / 2 ≤ v := path_high_cases w ε he (child b (s 0)) (Fin.tail s)
      rcases hh with hh | hh <;> rcases hv with hv | hv
      · left; simp [hh,hv]
      · right; linarith
      · right; linarith
      · right; linarith

theorem avg_pos (w : X → ℝ) (hw : ∀ i, 0 ≤ w i)
    {n : ℕ} {b : (Fin n → X) → ℝ} (hb : ∀ s, 0 ≤ b s) {s : Fin n → X}
    (h : 0 < weight w s*b s) :
    0 < avg w b := by
  rw [avg_as_sum]
  exact h.trans_le (Finset.single_le_sum (f:=fun i => weight w i*b i)
    (fun i _ => mul_nonneg (weight_nonneg w hw i) (hb i)) (Finset.mem_univ _))

private theorem branch_dominates (a d ε : ℝ) (ha : 0 < a) (hd : 0 < d)
    (he : 0 < ε) (h0 : highCharge ε a d = 0) :
    d ≤ Real.exp (clippedLog ε (ratio a d))*a := by
  have hr : 0 < ratio a d := div_pos hd ha
  have hh : ¬ Real.exp (2*ε) ≤ ratio a d := by
    intro h
    simp [highCharge,h] at h0
    linarith
  have hlog := Real.log_le_log hr (le_of_not_ge hh)
  rw [Real.log_exp] at hlog
  have hcl : Real.log (ratio a d) ≤ clippedLog ε (ratio a d) := by
    unfold clippedLog
    split_ifs with h
    · have h' := Real.log_le_log hr h
      rwa [Real.log_exp] at h'
    · simp only [min_eq_right hlog, le_refl]
  have hE := Real.exp_le_exp.mpr hcl
  rw [Real.exp_log hr] at hE
  exact (div_le_iff₀ ha).1 hE

theorem path_dominates (w : X → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (ε : ℝ) (he : 0 < ε) (he1 : ε ≤ 1/2) :
    {n : ℕ} → ∀ (b : (Fin n → X) → ℝ) (hb : ∀ s, 0 ≤ b s) (s : Fin n → X),
      pathSum (high w ε) b s = 0 →
      weight w s * b s ≤ Real.exp (16*n*ε^2 + 2*pathSum (low w ε) b s +
        pathSum (center w ε) b s) * (weight w s * avg w b)
  | 0, b, hb, s, _ => by
      have hh : s = Fin.elim0 := Subsingleton.elim _ _
      subst s
      simp [avg, weight, pathSum]
  | n+1, b, hb, s, hH => by
      by_cases hj : weight w s * b s = 0
      · rw [hj]
        exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (weight_nonneg w hw s)
          (avg_nonneg w hw b hb))
      let x := s 0
      let u := Fin.tail s
      let a := avg w b
      let d := avg w (child b x)
      have hh : 0 < weight w s * b s :=
        lt_of_le_of_ne (mul_nonneg (weight_nonneg w hw s) (hb s)) (Ne.symm hj)
      have ha : 0 < a := avg_pos w hw hb hh
      have hcu : 0 < weight w u * child b x u := by
        have hprod : 0 < w x*(weight w u*child b x u) := by
          change 0 < w x * (weight w u * b (Fin.cons (s 0) (Fin.tail s)))
          rw [Fin.cons_self_tail, ← mul_assoc]
          exact hh
        by_contra! hbad
        exact (not_le_of_gt hprod) (mul_nonpos_of_nonneg_of_nonpos (hw x) hbad)
      have hd : 0 < d := avg_pos w hw (fun i => hb _) hcu
      have heq : Fin.cons x u = s := Fin.cons_self_tail _
      rw [← heq, path_cons] at hH
      have h0 := highCharge_cases ε a d
      have hT := path_high_cases w ε he.le (child b x) u
      change highCharge ε a d + pathSum (high w ε) (child b x) u = 0 at hH
      obtain ⟨h0a,h0b⟩ : highCharge ε a d = 0 ∧ pathSum (high w ε) (child b x) u = 0 := by
        rcases h0 with hi|hi <;> rcases hT with hj|hj
        · exact ⟨hi,hj⟩
        · exfalso; linarith
        · exfalso; linarith
        · exfalso; linarith
      have hI := path_dominates w hw hn ε he he1 (child b x) (fun i => hb _) u h0b
      have hD := branch_dominates a d ε ha hd he h0a
      have hmean := meanClip_drift w (fun v => avg w (child b v)) ε a hw
        (fun i => avg_nonneg w hw _ (fun j => hb _)) hn ha (by rw [show a = avg w b from rfl, avg])
        he.le he1
      let rest := 16*(n:ℝ)*ε^2 + 2*pathSum (low w ε) (child b x) u +
        pathSum (center w ε) (child b x) u
      have hbound : clippedLog ε (ratio a d) + rest ≤
          16*((n+1:ℕ):ℝ)*ε^2 + 2*pathSum (low w ε) b s + pathSum (center w ε) b s := by
        rw [← heq, path_cons, path_cons]
        change _ ≤ _ + 2*(lowCharge w ε a _ + _) +
          (clippedLog ε (ratio a d) - meanClip w ε a _ + _)
        unfold rest
        push_cast
        linarith
      have hwe : weight w s = w x*weight w u := by
        rw [← heq]
        simp only [weight, Fin.cons_zero, Fin.tail_cons]
      calc
        weight w s * b s = w x*(weight w u * child b x u) := by
          rw [hwe, child, heq,mul_assoc]
        _ ≤ w x*(Real.exp rest * (weight w u*d)) :=
          mul_le_mul_of_nonneg_left hI (hw x)
        _ ≤ w x*(Real.exp rest * (weight w u*(Real.exp (clippedLog ε (ratio a d))*a))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hD (weight_nonneg w hw u)) (Real.exp_nonneg _)) (hw x)
        _ = Real.exp (clippedLog ε (ratio a d)+rest) * (weight w s * a) := by
          rw [Real.exp_add (clippedLog ε (ratio a d)) rest,hwe]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbound)
          (mul_nonneg (weight_nonneg w hw s) ha.le)

end DPBridge

/- DPChargedTail -/
namespace DPBridge

/-- Turn three nonnegative path charges into a finite max-information bound.
No independence or normalization is needed for this last step. -/
theorem finite_charged_maxInfo {Ω : Type} [Fintype Ω]
    (p q U L Z : Ω → ℝ) (ε θ t c b uBound lBound zBound : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hU : ∀ i, 0 ≤ U i) (hL : ∀ i, 0 ≤ L i)
    (hε : 0 < ε) (hθ : 0 < θ) (ht : 0 < t)
    (hdom : ∀ i, U i = 0 →
      p i ≤ Real.exp (b + 2 * L i + Z i) * q i)
    (hcount : ∀ i, U i = 0 ∨ ε/2 ≤ U i)
    (hu : ∑ i, p i * U i ≤ uBound)
    (hl : ∑ i, p i * L i ≤ lBound)
    (hz : ∑ i, p i * Real.exp (t*Z i) ≤ zBound)
    (S : Finset Ω) :
    ∑ i ∈ S, p i ≤ Real.exp (b + 2*θ + c) * (∑ i ∈ S, q i) +
      (2/ε)*uBound + lBound/θ + Real.exp (-t*c)*zBound := by
  let V : Ω → ℝ := fun i =>
    (2/ε)*(p i*U i) + (1/θ)*(p i*L i) +
      Real.exp (-t*c)*(p i*Real.exp (t*Z i))
  have hV : ∀ i, 0 ≤ V i := fun i => by
    have pi := hp i
    have ui := hU i
    have li := hL i
    dsimp [V]
    positivity
  have point : ∀ i, p i ≤ Real.exp (b + 2*θ + c) * q i + V i := by
    intro i
    have pi := hp i
    have qi := hq i
    have ui := hU i
    have li := hL i
    rcases hcount i with hzero | hpU
    · by_cases hiL : L i ≤ θ
      · by_cases hiZ : Z i ≤ c
        · have hh := hdom i hzero
          have hr : Real.exp (b + 2*L i + Z i) ≤ Real.exp (b + 2*θ + c) :=
            Real.exp_le_exp.mpr (by linarith)
          have hh' := mul_le_mul_of_nonneg_right hr (hq i)
          linarith [hV i]
        · have hh : (1:ℝ) ≤ Real.exp (-t*c)*Real.exp (t*Z i) := by
            rw [← Real.exp_add, ← Real.exp_zero]
            apply Real.exp_le_exp.mpr
            nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr (le_of_not_ge hiZ))]
          have hh' := mul_le_mul_of_nonneg_left hh (hp i)
          have h1 : 0 ≤ (2/ε)*(p i*U i) := by positivity
          have h2 : 0 ≤ (1/θ)*(p i*L i) := by positivity
          have h3 : 0 ≤ Real.exp (b + 2*θ + c)*q i := by positivity
          dsimp [V]
          nlinarith only [hh',h1,h2,h3]
      · have hh : 1 ≤ (1/θ)*L i := by
          rw [one_div, inv_mul_eq_div]
          apply (le_div_iff₀ hθ).2
          simpa using le_of_not_ge hiL
        have hh' := mul_le_mul_of_nonneg_left hh (hp i)
        have h1 : 0 ≤ (2/ε)*(p i*U i) := by positivity
        have h2 : 0 ≤ Real.exp (-t*c)*(p i*Real.exp (t*Z i)) := by positivity
        have h3 : 0 ≤ Real.exp (b + 2*θ + c)*q i := by positivity
        dsimp [V]
        nlinarith only [hh',h1,h2,h3]
    · have hh : 1 ≤ (2/ε)*U i := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hε).2
        linarith
      have hh' := mul_le_mul_of_nonneg_left hh (hp i)
      have h1 : 0 ≤ (1/θ)*(p i*L i) := by positivity
      have h2 : 0 ≤ Real.exp (-t*c)*(p i*Real.exp (t*Z i)) := by positivity
      have h3 : 0 ≤ Real.exp (b + 2*θ + c)*q i := by positivity
      dsimp [V]
      nlinarith only [hh',h1,h2,h3]
  have hsum : ∑ i, V i ≤ (2/ε)*uBound + lBound/θ + Real.exp (-t*c)*zBound := by
    have hu' := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2/ε by positivity)
    have hl' := mul_le_mul_of_nonneg_left hl (show 0 ≤ 1/θ by positivity)
    have hz' := mul_le_mul_of_nonneg_left hz (Real.exp_nonneg (-t*c))
    dsimp [V]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show lBound/θ = (1/θ)*lBound by ring]
    linarith
  calc
    ∑ i ∈ S, p i ≤ ∑ i ∈ S, (Real.exp (b+2*θ+c)*q i+V i) :=
      Finset.sum_le_sum (fun i _ => point i)
    _ = Real.exp (b+2*θ+c)*(∑ i ∈ S, q i) + (∑ i ∈ S, V i) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
      have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun i _ _ => hV i)
      linarith

end DPBridge

/- DPExactNumerics -/
namespace DPBridge

/-- Constants for the finite clipped-likelihood estimate. The three
exception budgets fit below the exact registered failure probability. -/
theorem rho_parameters {m ρ δ : ℝ} (hm : 1 ≤ m) (hr : 0 < ρ) (hr1 : ρ < 1 / 4)
    (hd : 0 ≤ δ)
    (hδ : δ ≤ ρ / Real.sqrt (8 * m * Real.log (1 / ρ)) * ρ ^ 6 / m ^ 2) :
    let L := Real.log (1 / ρ)
    let ε := ρ / Real.sqrt (8 * m * L)
    let θ := ρ / 4
    let c := 2 * ρ
    let t := c / (4 * m * ε^2)
    0 < ε ∧ ε ≤ 1/2 ∧ 0 < θ ∧ 0 < t ∧
      16*m*ε^2 + 2*θ + c ≤ 3*ρ ∧
      2*m*δ/ε + m*δ/θ + Real.exp (2*m*ε^2*t^2 - t*c) ≤ ρ^3 := by
  dsimp only
  let L := Real.log (1 / ρ)
  let R := Real.sqrt (8*m*L)
  let ε := ρ/R
  let θ := ρ/4
  let c := 2*ρ
  let t := c / (4*m*ε^2)
  change 0 < ε ∧ ε ≤ 1/2 ∧ 0 < θ ∧ 0 < t ∧
      16*m*ε^2 + 2*θ + c ≤ 3*ρ ∧
      2*m*δ/ε + m*δ/θ + Real.exp (2*m*ε^2*t^2 - t*c) ≤ ρ^3
  change δ ≤ ε * ρ^6 / m^2 at hδ
  have hp : 0 < m := by linarith
  have hL : 1 ≤ L := by
    have hex : Real.exp (1/2) ≤ 2 := by
      convert Real.exp_bound_div_one_sub_of_interval (x:=(1:ℝ)/2) (by norm_num)
        (by norm_num) using 1 <;> norm_num
    have hex4 : Real.exp 1 ≤ 4 := by
      rw [show (1:ℝ) = 1/2 + 1/2 by norm_num, Real.exp_add]
      exact (mul_le_mul hex hex (Real.exp_nonneg _) (by norm_num)).trans (by norm_num)
    have hu : (4:ℝ) ≤ 1/ρ := by
      apply (le_div_iff₀ hr).2; linarith
    have hl := Real.log_le_log (Real.exp_pos _) (hex4.trans hu)
    rwa [Real.log_exp] at hl
  have hN : 0 < 8*m*L := by positivity
  have hR : 0 < R := Real.sqrt_pos.2 hN
  have R2 : R^2 = 8*m*L := Real.sq_sqrt hN.le
  have hR1 : 1 ≤ R := by
    have hML := mul_le_mul hm hL (by norm_num) hp.le
    nlinarith only [R2, hR, hML]
  have he : 0 < ε := div_pos hr hR
  have heρ : ε ≤ ρ := by
    apply (div_le_iff₀ hR).2
    simpa using mul_le_mul_of_nonneg_left hR1 hr.le
  have heR : ε * R = ρ := by
    exact div_mul_cancel₀ _ hR.ne'
  have hscale : 8*m*ε^2*L = ρ^2 := by
    calc
      8*m*ε^2*L = ε^2*(8*m*L) := by ring
      _ = ε^2*R^2 := by rw [R2]
      _ = ρ^2 := by rw [← mul_pow, heR]
  have hk : 16*m*ε^2 ≤ ρ/2 := by
    have hb := mul_le_mul_of_nonneg_left hL (show 0 ≤ 8*m*ε^2 by positivity)
    have hρ := mul_le_mul_of_nonneg_left hr1.le hr.le
    nlinarith only [hb, hρ, hscale]
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hP : 0 < 4*m*ε^2 := by positivity
  have ht : 0 < t := by unfold t c; positivity
  have htP : t*(4*m*ε^2)=c := div_mul_cancel₀ _ hP.ne'
  have hρt : ρ*t = 4*L := by
    apply mul_right_cancel₀ hP.ne'
    calc
      ρ*t*(4*m*ε^2) = ρ*c := by rw [mul_assoc, htP]
      _ = 4*L*(4*m*ε^2) := by dsimp [c]; nlinarith only [hscale]
  have hexp : Real.exp (2*m*ε^2*t^2 - t*c) = ρ^4 := by
    have h1 : 2*m*ε^2*t^2 - t*c = -ρ*t := by
      have q := congrArg (fun u : ℝ => t*u) htP
      dsimp [c] at q
      dsimp [c]; linarith only [show t*(t*(4*m*ε^2))=t*(2*ρ) from q]
    have h2 : Real.exp (-L) = ρ := by
      change Real.exp (-(Real.log (1/ρ))) = ρ
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      simp [one_div]
    rw [h1, neg_mul, hρt, show -(4*L) = ((4:ℕ):ℝ)*(-L) by norm_num,
      Real.exp_nat_mul, h2]
  have hδ' : δ*m ≤ ε*ρ^6 := by
    have h := (le_div_iff₀ (by positivity : 0 < m^2)).1 hδ
    have hhm := mul_le_mul_of_nonneg_left hm (show 0 ≤ δ*m by positivity)
    nlinarith only [h, hhm]
  have h1 : 2*m*δ/ε ≤ 2*ρ^6 := by
    apply (div_le_iff₀ he).2
    nlinarith only [hδ']
  have h2 : m*δ/θ ≤ ρ^5 := by
    apply (div_le_iff₀ hθ).2
    have h5 : ρ ≤ 1/4 := hr1.le
    have h6 : ρ^7 ≤ ρ^6/4 := by
      nlinarith only [mul_le_mul_of_nonneg_right h5 (show 0 ≤ ρ^6 by positivity)]
    calc
      m*δ = δ*m := by ring
      _ ≤ ε*ρ^6 := hδ'
      _ ≤ ρ*ρ^6 := mul_le_mul_of_nonneg_right heρ (by positivity)
      _ = ρ^7 := by ring
      _ ≤ ρ^6/4 := h6
      _ = ρ^5*θ := by dsimp [θ]; ring
  have h3 : 2*ρ^6+ρ^5+ρ^4 ≤ ρ^3 := by
    have p4 : ρ^4 ≤ ρ^3/4 := by
      nlinarith only [mul_le_mul_of_nonneg_right hr1.le (show 0 ≤ ρ^3 by positivity)]
    have p5 : ρ^5 ≤ ρ^4/4 := by
      nlinarith only [mul_le_mul_of_nonneg_right hr1.le (show 0 ≤ ρ^4 by positivity)]
    have p6 : ρ^6 ≤ ρ^5/4 := by
      nlinarith only [mul_le_mul_of_nonneg_right hr1.le (show 0 ≤ ρ^5 by positivity)]
    linarith only [p4, p5, p6, show 0 ≤ ρ^3 by positivity]
  exact ⟨he, by linarith, hθ, ht, by dsimp [θ,c]; linarith,
    by rw [hexp]; linarith⟩

end DPBridge

/- DPFiniteMaxInfo -/
open scoped BigOperators
namespace DPBridge

variable {X Y : Type} [Fintype X] [Fintype Y]

def Valid (ε δ : ℝ) (n : ℕ) (b : (Fin n → X) → Y → ℝ) : Prop :=
  (∀ s y, 0 ≤ b s y) ∧ PrivateTree (Real.exp ε) δ n b

theorem valid_child {ε δ : ℝ} {n : ℕ} {b : (Fin (n+1) → X) → Y → ℝ}
    (h : Valid ε δ (n+1) b) (x : X) :
    Valid ε δ n (fun s y => b (Fin.cons x s) y) :=
  ⟨fun _ _ => h.1 _ _, private_child h.2 x⟩

private theorem current_low_budget (w : X → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {ε δ : ℝ} (he : 0 ≤ ε) (hδ : 0 ≤ δ)
    {n : ℕ} (b : (Fin (n+1) → X) → Y → ℝ) (hb : Valid ε δ (n+1) b) :
    (∑ x, w x*(∑ y, avg w (child (fun s => b s y) x) * low w ε n (fun s => b s y) x)) ≤ δ := by
  let a y := avg w (fun s => b s y)
  let d x y := avg w (child (fun s => b s y) x)
  let L y := lowCharge w ε (a y) (fun x => d x y)
  have hA y : a y = ∑ x, w x * d x y := by unfold a d; rw [avg]
  have hA0 y : 0 ≤ a y := avg_nonneg w hw _ (fun s => hb.1 s y)
  have hrow x := (child_average_dp w hw h1 hb.2 x).2
  change (∑ x, w x*(∑ y, d x y * L y)) ≤ δ
  calc
    _ = ∑ y, a y * L y := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [hA, Finset.sum_mul]
      simp only [mul_assoc]
    _ ≤ ∑ y, ∑ x, w x * max (Real.exp (-ε)*a y - d x y) 0 :=
      Finset.sum_le_sum (fun y _ => scaled_lowCharge w (fun x => d x y) ε (a y) (hA0 y) hw)
    _ = ∑ x, w x * (∑ y, max (Real.exp (-ε)*a y - d x y) 0) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ x, w x * δ := by
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hw x)
      have hh := RowDP.reverse_deficit (d x) a ε δ (hrow x)
      exact hh.trans (by
        have hE := Real.exp_le_one_iff.mpr (neg_nonpos.mpr he)
        nlinarith only [mul_le_mul_of_nonneg_right hE hδ])
    _ = δ := by rw [← Finset.sum_mul, h1, one_mul]

private theorem current_high_budget (w : X → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {ε δ : ℝ} (he : 0 ≤ ε) (he1 : ε ≤ 1) {n : ℕ}
    (b : (Fin (n+1) → X) → Y → ℝ) (hb : Valid ε δ (n+1) b) :
    (∑ x, w x*(∑ y, avg w (child (fun s => b s y) x) * high w ε n (fun s => b s y) x)) ≤ δ := by
  let a y := avg w (fun s => b s y)
  let d x y := avg w (child (fun s => b s y) x)
  have hA0 y : 0 ≤ a y := avg_nonneg w hw _ (fun s => hb.1 s y)
  have hrow x := (child_average_dp w hw h1 hb.2 x).1
  change (∑ x, w x*(∑ y, d x y * highCharge ε (a y) (d x y))) ≤ δ
  calc
    _ ≤ ∑ x, w x * (∑ y, max (d x y - Real.exp ε*a y) 0) := by
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hw x)
      exact Finset.sum_le_sum fun y _ => scaled_highCharge ε (a y) (d x y) he he1 (hA0 y)
    _ ≤ ∑ x, w x * δ := by
      exact Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (RowDP.hockey (d x) a (Real.exp ε) δ (hrow x)) (hw x)
    _ = δ := by rw [← Finset.sum_mul, h1, one_mul]

theorem finite_privacy_bound (w : X → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {n : ℕ} (b : (Fin n → X) → Y → ℝ) (hnorm : ∀ s, ∑ y, b s y = 1)
    {ε δ θ c t : ℝ} (he : 0 < ε) (he1 : ε ≤ 1/2) (hδ : 0 ≤ δ) (hθ : 0 < θ) (ht : 0 < t)
    (hb : Valid ε δ n b) (S : Finset ((Fin n → X) × Y)) :
    ∑ i ∈ S, weight w i.1 * b i.1 i.2 ≤
      Real.exp (16*n*ε^2 + 2*θ + c) * (∑ i ∈ S, weight w i.1 * avg w (fun s => b s i.2)) +
      2*n*δ/ε + n*δ/θ + Real.exp (2*n*ε^2*t^2-t*c) := by
  let p (i : (Fin n → X) × Y) := weight w i.1 * b i.1 i.2
  let q (i : (Fin n → X) × Y) := weight w i.1 * avg w (fun s => b s i.2)
  let U (i : (Fin n → X) × Y) := pathSum (high w ε) (fun s => b s i.2) i.1
  let L (i : (Fin n → X) × Y) := pathSum (low w ε) (fun s => b s i.2) i.1
  let Z (i : (Fin n → X) × Y) := pathSum (center w ε) (fun s => b s i.2) i.1
  have hp i : 0 ≤ p i := mul_nonneg (weight_nonneg w hw _) (hb.1 _ _)
  have hq i : 0 ≤ q i := mul_nonneg (weight_nonneg w hw _) (avg_nonneg w hw _ (fun s => hb.1 s i.2))
  have hl i : 0 ≤ L i := path_low_nonneg w hw _ _ _
  have hu i : U i = 0 ∨ ε/2 ≤ U i := path_high_cases w ε he.le _ _
  have hu0 i : 0 ≤ U i := by rcases hu i with h|h <;> linarith
  have hd i (hz : U i = 0) :
      p i ≤ Real.exp (16*n*ε^2 + 2*L i + Z i) * q i :=
    path_dominates w hw h1 ε he he1 _ (fun s => hb.1 s i.2) _ hz
  have hU : (∑ i, p i*U i) ≤ n*δ := by
    change (∑ i, weight w i.1 * b i.1 i.2 * U i) ≤ n*δ
    rw [Fintype.sum_prod_type]
    simp only [mul_assoc, ← Finset.mul_sum]
    exact path_budget w hw h1 (fun _ => high w ε) δ (Valid ε δ)
      (fun _ _ => valid_child) (fun _ B hB => current_high_budget w hw h1 he.le (by linarith) B hB) b hb
  have hL : (∑ i, p i*L i) ≤ n*δ := by
    change (∑ i, weight w i.1 * b i.1 i.2 * L i) ≤ n*δ
    rw [Fintype.sum_prod_type]
    simp only [mul_assoc, ← Finset.mul_sum]
    exact path_budget w hw h1 (fun _ => low w ε) δ (Valid ε δ)
      (fun _ _ => valid_child) (fun _ B hB => current_low_budget w hw h1 he.le hδ B hB) b hb
  have hZ : (∑ i, p i*Real.exp (t*Z i)) ≤ Real.exp (2*n*ε^2*t^2) := by
    have hc (y : Y) : ∑ s, weight w s * (b s y * Real.exp (t*Z (s,y))) ≤
        avg w (fun s => b s y)*Real.exp (2*n*ε^2*t^2) := by
      have hh := path_mgf w hw (center w ε) t (2*ε^2*t^2)
        (fun k B hB => meanClip_mgf w (fun i => avg w (child B i)) ε (avg w B) t
          hw (fun i => avg_nonneg w hw _ (fun s => hB _)) (avg_nonneg w hw B hB)
          (by rw [avg]) he.le) (fun s => b s y) (fun s => hb.1 s y)
      rwa [show (n:ℝ)*(2*ε^2*t^2) = 2*n*ε^2*t^2 by ring] at hh
    have hAB : (∑ y, avg w (fun s => b s y)) = 1 := by
      simp only [avg_as_sum]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hnorm, mul_one, weight_sum w h1]
    unfold p
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [mul_assoc]
    calc
      _ ≤ ∑ y, avg w (fun s => b s y)*Real.exp (2*n*ε^2*t^2) :=
        Finset.sum_le_sum (fun y _ => hc y)
      _ = _ := by rw [← Finset.sum_mul, hAB, one_mul]; congr 1; ring
  have HH := finite_charged_maxInfo p q U L Z ε θ t c (16*n*ε^2)
    (n*δ) (n*δ) (Real.exp (2*n*ε^2*t^2)) hp hq hu0 hl he hθ ht hd hu hU hL hZ S
  change _ ≤ _
  dsimp only [p,q] at HH
  rw [← Real.exp_add, show -t*c+(2*n*ε^2*t^2) = 2*n*ε^2*t^2-t*c by ring,
    show (2/ε)*(n*δ) = 2*n*δ/ε by ring] at HH
  linarith

theorem finite_rho_privacy_bound (w : X → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {n : ℕ} (hn : 0 < n) (b : (Fin n → X) → Y → ℝ) (hnorm : ∀ s, ∑ y, b s y = 1)
    {ρ δ : ℝ} (hr : 0 < ρ) (hr1 : ρ < 1/4) (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ ρ / Real.sqrt (8 * n * Real.log (1 / ρ)) * ρ ^ 6 / (n:ℝ) ^ 2)
    (hb : Valid (ρ / Real.sqrt (8 * n * Real.log (1 / ρ))) δ n b)
    (S : Finset ((Fin n → X) × Y)) :
    ∑ i ∈ S, weight w i.1 * b i.1 i.2 ≤
      Real.exp (3*ρ) * (∑ i ∈ S, weight w i.1 * avg w (fun s => b s i.2)) + ρ^3 := by
  let ε := ρ / Real.sqrt (8*n*Real.log (1/ρ))
  let θ := ρ/4
  let c := 2*ρ
  let t := c / (4*n*ε^2)
  have heN : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨he, he1, hθ, ht, hK, hB⟩ := rho_parameters heN hr hr1 hδ hδ1
  have hh := finite_privacy_bound w hw h1 b hnorm (c := c) he he1 hδ hθ ht hb S
  have hQ : 0 ≤ ∑ i ∈ S, weight w i.1 * avg w (fun s => b s i.2) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (weight_nonneg w hw _)
      (avg_nonneg w hw _ (fun s => hb.1 s i.2))
  have h := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hK) hQ
  linarith only [hh,h,hB]

end DPBridge

/- DPCoarseAlgebra -/
open MeasureTheory MeasurableSpace
open scoped ENNReal symmDiff

namespace DPBridge

structure FinObs (X : Type) [MeasurableSpace X] where
  code : Type
  finite : Fintype code
  see : X → code
  measurable_fiber : ∀ i, MeasurableSet (see ⁻¹' ({i} : Set code))

attribute [instance] FinObs.finite

namespace FinObs
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem measurable_preimage (o : FinObs X) (s : Set o.code) :
    MeasurableSet (o.see ⁻¹' s) := by
  letI : Finite s := Set.Finite.to_subtype (Set.toFinite s)
  have he : o.see ⁻¹' s = ⋃ i : s, o.see ⁻¹' ({i.1} : Set o.code) := by
    ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩, fun ⟨i,hi⟩ => hi.symm ▸ i.2⟩
  rw [he]
  exact MeasurableSet.iUnion (fun i => o.measurable_fiber i.1)

def trivial (X : Type) [MeasurableSpace X] : FinObs X :=
  ⟨Unit, inferInstance, fun _ => (), by intro i; cases i; simpa using MeasurableSet.univ⟩

def join (a b : FinObs X) : FinObs X :=
  ⟨a.code × b.code, inferInstance, fun x => (a.see x, b.see x), by
    intro i
    have hh : (fun x => (a.see x,b.see x)) ⁻¹' ({i} : Set (a.code × b.code)) =
        (a.see ⁻¹' {i.1}) ∩ (b.see ⁻¹' {i.2}) := by cases i; ext x; simp
    rw [hh]
    exact (a.measurable_fiber i.1).inter (b.measurable_fiber i.2)⟩

noncomputable def bits {ι : Type} [Fintype ι] (A : ι → Set X) (hA : ∀ i, MeasurableSet (A i)) :
    FinObs X := by
  classical
  refine ⟨ι → Bool, inferInstance, fun x i => decide (x ∈ A i), ?_⟩
  intro b
  have hh : (fun x i => decide (x ∈ A i)) ⁻¹' ({b} : Set (ι → Bool)) =
      ⋂ i, (if b i then A i else (A i)ᶜ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_singleton_iff]
    rw [funext_iff]
    apply forall_congr' (fun i => ?_)
    cases e : b i <;> simp [e]
  rw [hh]
  exact MeasurableSet.iInter (fun i => by split_ifs; exact hA i; exact (hA i).compl)

def seeSample {n : ℕ} (a : FinObs X) (s : Fin n → X) : Fin n → a.code := fun i => a.see (s i)

def seeJoint {n : ℕ} (a : FinObs X) (b : FinObs Y) (s : (Fin n → X) × Y) :
    (Fin n → a.code) × b.code :=
  (a.seeSample s.1, b.see s.2)

theorem sample_fiber {n : ℕ} (a : FinObs X) (s : Fin n → a.code) :
    a.seeSample ⁻¹' ({s} : Set (Fin n → a.code)) =
      Set.univ.pi (fun i => a.see ⁻¹' ({s i} : Set a.code)) := by ext x; simp [seeSample,funext_iff]

theorem measurable_joint_fiber {n : ℕ} (a : FinObs X) (b : FinObs Y)
    (i : (Fin n → a.code) × b.code) :
    MeasurableSet (a.seeJoint b ⁻¹' {i}) := by
  have h : a.seeJoint b ⁻¹' {i} = (a.seeSample ⁻¹' {i.1}) ×ˢ (b.see ⁻¹' {i.2}) := by
    cases i; ext x; simp [seeJoint]
  rw [h, sample_fiber]
  exact (MeasurableSet.univ_pi (fun i => a.measurable_fiber _)).prod (b.measurable_fiber _)
end FinObs

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def Coarse {n : ℕ} (O : Set ((Fin n → X) × Y)) : Prop :=
  ∃ (a : FinObs X) (b : FinObs Y) (T : Set ((Fin n → a.code) × b.code)),
    O = a.seeJoint b ⁻¹' T

theorem coarse_measurable {n : ℕ} {O : Set ((Fin n → X) × Y)} (h : Coarse O) :
    MeasurableSet O := by
  rcases h with ⟨a,b,T,rfl⟩
  let o : FinObs ((Fin n → X) × Y) :=
    ⟨(Fin n → a.code) × b.code, inferInstance, a.seeJoint b, a.measurable_joint_fiber b⟩
  exact o.measurable_preimage T

theorem coarse_rect {n : ℕ} (A : Fin n → Set X) (B : Set Y)
    (hA : ∀ i, MeasurableSet (A i)) (hB : MeasurableSet B) :
    Coarse (Set.univ.pi A ×ˢ B) := by
  classical
  let a := FinObs.bits A hA
  let b := FinObs.bits (fun _ : Unit => B) (fun _ => hB)
  refine ⟨a,b,{u | (∀ i, u.1 i i = true) ∧ u.2 () = true},?_⟩
  ext s
  change _ ↔ (∀ i, decide (s.1 i ∈ A i) = true) ∧ decide (s.2 ∈ B) = true
  simp

private theorem coarse_univ (n : ℕ) : Coarse (Set.univ : Set ((Fin n → X) × Y)) :=
  ⟨FinObs.trivial X, FinObs.trivial Y, Set.univ, Set.preimage_univ.symm⟩

theorem coarse_algebra (n : ℕ) : IsSetAlgebra {s : Set ((Fin n → X) × Y) | Coarse s} := by
  refine ⟨⟨FinObs.trivial X, FinObs.trivial Y, ∅, Set.preimage_empty.symm⟩, ?_, ?_⟩
  · rintro O ⟨a,b,T,rfl⟩
    exact ⟨a,b,Tᶜ,Set.preimage_compl.symm⟩
  · rintro O O' ⟨a,b,T,rfl⟩ ⟨a',b',T',rfl⟩
    refine ⟨a.join a', b.join b',
      {u | ((fun i => (u.1 i).1),u.2.1) ∈ T ∨ ((fun i => (u.1 i).2),u.2.2) ∈ T'}, ?_⟩
    rfl

theorem coarse_generates (n : ℕ) :
    MeasurableSpace.generateFrom {s : Set ((Fin n → X) × Y) | Coarse s} =
      (inferInstance : MeasurableSpace ((Fin n → X) × Y)) := by
  apply le_antisymm
  · exact MeasurableSpace.generateFrom_le (fun _ hs => coarse_measurable hs)
  let C : Set (Set (Fin n → X)) :=
    Set.pi Set.univ '' Set.pi Set.univ (fun _ => {s : Set X | MeasurableSet s})
  have hC : generateFrom C = (inferInstance : MeasurableSpace (Fin n → X)) := generateFrom_pi
  rw [← generateFrom_eq_prod hC generateFrom_measurableSet]
  · apply generateFrom_mono
    rintro O ⟨_, ⟨A,hA,rfl⟩, B,hB,rfl⟩
    exact coarse_rect A B (fun i => hA i (Set.mem_univ _)) hB
  · exact ⟨fun _ => Set.univ, fun _ => ⟨fun _ => Set.univ, fun i _ => MeasurableSet.univ,
      by simp⟩, Set.iUnion_const _⟩
  · exact isCountablySpanning_measurableSet

end DPBridge

/- DPCoarseDensity -/
open MeasureTheory MeasurableSpace
open scoped ENNReal symmDiff

namespace DPBridge

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

/-- A linear mass comparison on finite observations extends to the full product
sigma-algebra by approximating under the sum of the two measures. -/
theorem extend_coarse (μ ν : Measure ((Fin n → X) × Y))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {R B : ℝ} (hR : 0 ≤ R)
    (hco : ∀ s, Coarse s → μ.real s ≤ R*ν.real s+B)
    (s : Set ((Fin n → X) × Y)) (hs : MeasurableSet s) :
    μ.real s ≤ R*ν.real s+B := by
  by_contra! hbad
  let e := (μ.real s - R*ν.real s - B)/(2*(R+1))
  have he : 0 < e := by dsimp [e]; apply div_pos (by linarith); positivity
  obtain ⟨t, hct, ht⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (coarse_algebra (X:=X) (Y:=Y) n).isSetRing
    (μ := μ+ν)
    ⟨{Set.univ}, Set.countable_singleton _, by simpa using
      (coarse_algebra (X:=X) (Y:=Y) n).univ_mem, by simp⟩
    (coarse_generates (X:=X) (Y:=Y) n).symm hs (ENNReal.ofReal_pos.mpr he)
  have htμ : μ (t ∆ s) < ENNReal.ofReal e := by
    apply lt_of_le_of_lt _ ht
    simp [Measure.add_apply]
  have htν : ν (t ∆ s) < ENNReal.ofReal e := by
    apply lt_of_le_of_lt _ ht
    simp [Measure.add_apply]
  have conv (ξ : Measure ((Fin n → X) × Y)) [IsFiniteMeasure ξ]
      (h : ξ (t ∆ s) < ENNReal.ofReal e) : ξ.real (t ∆ s) < e := by
    have hh := (ENNReal.toReal_lt_toReal (measure_ne_top ξ _) ENNReal.ofReal_ne_top).2 h
    simpa [Measure.real, ENNReal.toReal_ofReal he.le] using hh
  have hm := (abs_le.mp (abs_measureReal_sub_le_measureReal_symmDiff (μ:=μ)
    (coarse_measurable hct).nullMeasurableSet hs.nullMeasurableSet)).1
  have hv := (abs_le.mp (abs_measureReal_sub_le_measureReal_symmDiff (μ:=ν)
    (coarse_measurable hct).nullMeasurableSet hs.nullMeasurableSet)).2
  have bm : μ.real s ≤ μ.real t + e := by linarith [conv μ htμ]
  have bv : ν.real t ≤ ν.real s + e := by linarith [conv ν htν]
  have hM := mul_le_mul_of_nonneg_left bv hR
  have hT := hco t hct
  have hE : 2*(R+1)*e = μ.real s-R*ν.real s-B := by
    unfold e
    field_simp (disch := positivity)
  have hN : 0 < (R+1)*e := by positivity
  nlinarith only [bm,hM,hT,hE,hN]

end DPBridge

/- DPCoarseCell -/
open MeasureTheory
open scoped ENNReal BigOperators
namespace DPBridge

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem FinObs.mass_partition (a : FinObs X) (μ : Measure X) (S : Finset a.code) :
    μ (a.see ⁻¹' (↑S : Set a.code)) = ∑ i ∈ S, μ (a.see ⁻¹' {i}) := by
  classical
  have hh : a.see ⁻¹' (↑S : Set a.code) = ⋃ i ∈ S, a.see ⁻¹' {i} := by
    ext x; simp [eq_comm]
  rw [hh]
  apply measure_biUnion_finset
  · intro i _ j _ hij
    exact Set.disjoint_left.mpr fun x hi hj => hij (hi.symm.trans hj)
  · exact fun i _ => a.measurable_fiber i

theorem FinObs.mass_univ (a : FinObs X) (μ : Measure X) :
    ∑ i, μ (a.see ⁻¹' {i}) = μ Set.univ := by
  rw [← a.mass_partition μ Finset.univ, Finset.coe_univ, Set.preimage_univ]

noncomputable def fillCell (a : FinObs X) (D : ProbabilityMeasure X) (x₀ : X)
    (i : a.code) : Measure X :=
  let μ : Measure X := D
  let S := a.see ⁻¹' ({i} : Set a.code)
  if μ S = 0 then Measure.dirac x₀ else (μ S)⁻¹ • μ.restrict S

instance fillCell_prob (a : FinObs X) (D : ProbabilityMeasure X) (x₀ : X) (i : a.code) :
    IsProbabilityMeasure (fillCell a D x₀ i) := by
  classical
  unfold fillCell
  dsimp only
  split_ifs with h
  · infer_instance
  · constructor
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      ENNReal.inv_mul_cancel h (measure_ne_top (D : Measure X) _)]

theorem restrict_cell (a : FinObs X) (D : ProbabilityMeasure X) (x₀ : X) (i : a.code) :
    (D : Measure X).restrict (a.see ⁻¹' {i}) =
      (D : Measure X) (a.see ⁻¹' {i}) • fillCell a D x₀ i := by
  classical
  unfold fillCell
  dsimp only
  split_ifs with h
  · rw [h, zero_smul, Measure.restrict_eq_zero.mpr h]
  · rw [smul_smul, ENNReal.mul_inv_cancel h (measure_ne_top (D : Measure X) _), one_smul]

noncomputable def fillSample {n : ℕ} (a : FinObs X) (D : ProbabilityMeasure X)
    (x₀ : X) (t : Fin n → a.code) : Measure (Fin n → X) :=
  Measure.pi (fun i => fillCell a D x₀ (t i))

instance fillSample_prob {n : ℕ} (a : FinObs X) (D : ProbabilityMeasure X)
    (x₀ : X) (t : Fin n → a.code) : IsProbabilityMeasure (fillSample a D x₀ t) := by
  unfold fillSample
  infer_instance

noncomputable def obsPrior (a : FinObs X) (D : ProbabilityMeasure X) (i : a.code) : ℝ :=
  (D : Measure X).real (a.see ⁻¹' {i})

theorem obsPrior_norm (a : FinObs X) (D : ProbabilityMeasure X) :
    ∑ i, obsPrior a D i = 1 := by
  unfold obsPrior Measure.real
  rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top (D : Measure X) _),
    a.mass_univ,measure_univ, ENNReal.toReal_one]

theorem weight_eq_prod {K : Type} (w : K → ℝ) :
    {n : ℕ} → ∀ t : Fin n → K, weight w t = ∏ i, w (t i)
  | 0, _ => by simp [weight]
  | n+1, t => by
      rw [weight,Fin.prod_univ_succ,weight_eq_prod]
      rfl

theorem restrict_sample_cell {n : ℕ} (a : FinObs X) (D : ProbabilityMeasure X)
    (x₀ : X) (t : Fin n → a.code) :
    (Measure.pi (fun _ : Fin n => (D : Measure X))).restrict (a.seeSample ⁻¹' {t}) =
      ENNReal.ofReal (weight (obsPrior a D) t) • fillSample a D x₀ t := by
  rw [a.sample_fiber, Measure.restrict_pi_pi]
  unfold fillSample
  apply Measure.pi_eq
  intro S hS
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
  simp_rw [restrict_cell a D x₀, Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  congr 1
  rw [weight_eq_prod]
  unfold obsPrior Measure.real
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
  simp [ENNReal.ofReal_toReal, measure_ne_top]


theorem sample_cell_mass {n : ℕ} (a : FinObs X) (D : ProbabilityMeasure X)
    (x₀ : X) (t : Fin n → a.code) :
    (Measure.pi (fun _ : Fin n => (D : Measure X))) (a.seeSample ⁻¹' {t}) =
      ENNReal.ofReal (weight (obsPrior a D) t) := by
  have he := congrArg (fun (μ : Measure (Fin n → X)) => μ Set.univ) (restrict_sample_cell a D x₀ t)
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Measure.smul_apply,
    smul_eq_mul, measure_univ, mul_one] at he
  exact he

end DPBridge

/- DPCoarseAverage -/
open MeasureTheory DPVerify
open scoped ENNReal BigOperators
namespace DPBridge

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

theorem measurable_run_slice (A : RandAlg X Y n) (s : Fin n → X) :
    Measurable (A.run s) := A.measurable_run.comp (measurable_const.prodMk measurable_id)

instance output_law_prob (A : RandAlg X Y n) (s : Fin n → X) : IsProbabilityMeasure (A.law s) :=
  Measure.isProbabilityMeasure_map (measurable_run_slice A s).aemeasurable

theorem measurable_outputMass (A : RandAlg X Y n) {C : Set Y} (hC : MeasurableSet C) :
    Measurable (fun s => A.law s C) := by
  let S := (Function.uncurry A.run) ⁻¹' C
  have hh : (fun s => A.law s C) = fun s => A.P (Prod.mk s ⁻¹' S) := by
    funext s
    rw [RandAlg.law,Measure.map_apply (measurable_run_slice A s) hC]
    rfl
  rw [hh]
  exact measurable_measure_prodMk_left (A.measurable_run hC)

def LocalDP (A : RandAlg X Y n) (ε δ : ℝ) : Prop :=
  ∀ s t j, (∀ i : Fin n, i ≠ j → s i = t i) → ∀ C : Set Y, MeasurableSet C →
    A.law s C ≤ ENNReal.ofReal (Real.exp ε) * A.law t C + ENNReal.ofReal δ

noncomputable def averageMass (A : RandAlg X Y n) (μ : Measure (Fin n → X)) (C : Set Y) :
    ℝ≥0∞ := ∫⁻ s, A.law s C ∂μ

theorem averageMass_le_one (A : RandAlg X Y n) (μ : Measure (Fin n → X)) [IsProbabilityMeasure μ]
    (C : Set Y) : averageMass A μ C ≤ 1 := by
  calc
    _ ≤ ∫⁻ _ : Fin n → X, 1 ∂μ := lintegral_mono fun s => (measure_mono (Set.subset_univ C)).trans_eq (measure_univ (μ:=A.law s))
    _ = _ := by simp

theorem lintegral_pair_bound {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω₁) (ν : Measure Ω₂) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : Ω₁ → ℝ≥0∞) (g : Ω₂ → ℝ≥0∞)
    (hg : Measurable g) (a b : ℝ≥0∞) (h : ∀ x y, f x ≤ a*g y+b) :
    ∫⁻ x, f x ∂μ ≤ a*(∫⁻ y, g y ∂ν)+b := by
  have hstep x : f x ≤ a*(∫⁻ y, g y ∂ν)+b := by
    calc
      f x = ∫⁻ _ : Ω₂, f x ∂ν := by simp
      _ ≤ ∫⁻ y, a*g y+b ∂ν := lintegral_mono (h x)
      _ = _ := by rw [lintegral_add_left (f := fun y => a*g y) (measurable_const.mul hg), lintegral_const_mul _ hg]; simp
  calc
    _ ≤ ∫⁻ _ : Ω₁, (a*(∫⁻ y, g y ∂ν)+b) ∂μ := lintegral_mono hstep
    _ = _ := by simp

theorem averaged_private {m : ℕ} (A : RandAlg X Y (m+1)) {ε δ : ℝ} (hA : LocalDP A ε δ)
    (a : FinObs X) (D : ProbabilityMeasure X) (x₀ : X)
    (s t : Fin (m+1) → a.code) (j : Fin (m+1))
    (hst : ∀ i, i ≠ j → s i = t i) (C : Set Y) (hC : MeasurableSet C) :
    averageMass A (fillSample a D x₀ s) C ≤
      ENNReal.ofReal (Real.exp ε)*averageMass A (fillSample a D x₀ t) C + ENNReal.ofReal δ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => X) j
  let ν := Measure.pi (fun i : Fin m => fillCell a D x₀ (s (j.succAbove i)))
  let μs := fillCell a D x₀ (s j)
  let μt := fillCell a D x₀ (t j)
  let g (u : X × (Fin m → X)) := A.law (e.symm u) C
  have hg : Measurable g := (measurable_outputMass A hC).comp e.symm.measurable
  haveI : IsProbabilityMeasure μs := fillCell_prob ..
  haveI : IsProbabilityMeasure μt := fillCell_prob ..
  haveI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hP₁ : MeasurePreserving e (fillSample a D x₀ s) (μs.prod ν) :=
    measurePreserving_piFinSuccAbove (fun i => fillCell a D x₀ (s i)) j
  have hP₂ : MeasurePreserving e (fillSample a D x₀ t) (μt.prod ν) := by
    have hh : (fun i : Fin m => fillCell a D x₀ (t (j.succAbove i))) =
        (fun i : Fin m => fillCell a D x₀ (s (j.succAbove i))) := by
      funext i; rw [hst _ (j.succAbove_ne i)]
    have hh' := measurePreserving_piFinSuccAbove (fun i => fillCell a D x₀ (t i)) j
    change MeasurePreserving e (fillSample a D x₀ t) (μt.prod (Measure.pi _)) at hh'
    rw [hh] at hh'
    exact hh'
  have hi (r : Fin (m+1) → a.code) (μ : Measure X) [IsProbabilityMeasure μ]
      (hp : MeasurePreserving e (fillSample a D x₀ r) (μ.prod ν)) :
      averageMass A (fillSample a D x₀ r) C = ∫⁻ u, ∫⁻ x, g (x,u) ∂μ ∂ν := by
    have hh := hp.lintegral_comp hg
    simpa only [averageMass, g, MeasurableEquiv.symm_apply_apply, ← lintegral_prod_symm' g hg] using hh
  rw [hi s μs hP₁, hi t μt hP₂]
  let M := ENNReal.ofReal (Real.exp ε)
  let Δ := ENNReal.ofReal δ
  have hstep (u : Fin m → X) (x y : X) : g (x,u) ≤ M*g (y,u)+Δ := by
    apply hA _ _ j _ C hC
    intro i hi
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hi
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
  have hrhs : Measurable (fun u => ∫⁻ x, g (x,u) ∂μt) := hg.lintegral_prod_left'
  calc
    _ ≤ ∫⁻ u, M*(∫⁻ x, g (x,u) ∂μt)+Δ ∂ν := by
      apply lintegral_mono
      intro u
      exact lintegral_pair_bound μs μt _ _ (hg.comp (measurable_id.prodMk measurable_const))
        M Δ (hstep u)
    _ = _ := by rw [lintegral_add_left (f := fun u => M*(∫⁻ x, g (x,u) ∂μt)) (measurable_const.mul hrhs),lintegral_const_mul _ hrhs]; simp [M, Δ]

noncomputable def coarseMass {n : ℕ} (A : RandAlg X Y n) (a : FinObs X) (b : FinObs Y)
    (D : ProbabilityMeasure X) (x₀ : X) (s : Fin n → a.code) (y : b.code) : ℝ :=
  (averageMass A (fillSample a D x₀ s) (b.see ⁻¹' {y})).toReal

theorem coarseMass_nonneg (A : RandAlg X Y n) (a : FinObs X) (b : FinObs Y)
    (D : ProbabilityMeasure X) (x₀ : X) (s : Fin n → a.code) (y : b.code) :
    0 ≤ coarseMass A a b D x₀ s y := ENNReal.toReal_nonneg

theorem coarseMass_event (A : RandAlg X Y n) (a : FinObs X) (b : FinObs Y)
    (D : ProbabilityMeasure X) (x₀ : X) (s : Fin n → a.code) (V : Finset b.code) :
    ∑ y ∈ V, coarseMass A a b D x₀ s y =
      (averageMass A (fillSample a D x₀ s) (b.see ⁻¹' (↑V : Set b.code))).toReal := by
  unfold coarseMass
  rw [← ENNReal.toReal_sum (fun y _ => ne_top_of_le_ne_top ENNReal.one_ne_top
    (averageMass_le_one A _ (b.see ⁻¹' {y})))]
  unfold averageMass
  rw [← lintegral_finsetSum V
      (fun y _ => measurable_outputMass A (b.measurable_fiber y))]
  congr 1
  apply lintegral_congr
  intro t
  exact (b.mass_partition (A.law t) V).symm

theorem coarseMass_norm (A : RandAlg X Y n) (a : FinObs X) (b : FinObs Y)
    (D : ProbabilityMeasure X) (x₀ : X) (s : Fin n → a.code) :
    ∑ y, coarseMass A a b D x₀ s y = 1 := by
  rw [coarseMass_event,Finset.coe_univ,Set.preimage_univ]
  simp [averageMass]

theorem coarseMass_valid {m : ℕ} (A : RandAlg X Y (m+1)) {ε δ : ℝ} (hA : LocalDP A ε δ)
    (hδ : 0 ≤ δ) (a : FinObs X) (b : FinObs Y) (D : ProbabilityMeasure X) (x₀ : X) :
    Valid ε δ (m+1) (coarseMass A a b D x₀) := by
  refine ⟨coarseMass_nonneg A a b D x₀,?_⟩
  intro s t j hst V
  simp only [coarseMass_event]
  let C := b.see ⁻¹' (↑V : Set b.code)
  have h := averaged_private A hA a D x₀ s t j hst C (b.measurable_preimage _)
  have M s : averageMass A (fillSample a D x₀ s) C ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (averageMass_le_one A _ C)
  have H := (ENNReal.toReal_le_toReal (M s) (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (M t), ENNReal.ofReal_ne_top⟩)).2 h
  simpa only [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (M t)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal hδ] using H

end DPBridge

/- DPCoarseJoint -/
open MeasureTheory DPVerify
open scoped ENNReal BigOperators
namespace DPBridge

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

theorem measurable_run_joint (A : RandAlg X Y n) :
    Measurable (fun u : (Fin n → X) × A.Ω => (u.1, A.run u.1 u.2)) :=
  measurable_fst.prodMk A.measurable_run

instance jointLaw_prob (A : RandAlg X Y n) (D : ProbabilityMeasure X) :
    IsProbabilityMeasure (jointLaw A D) :=
  Measure.isProbabilityMeasure_map (measurable_run_joint A).aemeasurable

instance productLaw_prob (A : RandAlg X Y n) (D : ProbabilityMeasure X) :
    IsProbabilityMeasure (productLaw A D) := by
  letI : IsProbabilityMeasure ((jointLaw A D).map Prod.snd) :=
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  unfold productLaw
  infer_instance

theorem joint_rect_formula (A : RandAlg X Y n) (D : ProbabilityMeasure X)
    {S : Set (Fin n → X)} {C : Set Y} (hS : MeasurableSet S) (hC : MeasurableSet C) :
    jointLaw A D (S ×ˢ C) = averageMass A ((Measure.pi fun _ : Fin n => (D : Measure X)).restrict S) C := by
  unfold jointLaw averageMass
  rw [Measure.map_apply (measurable_run_joint A) (hS.prod hC),
    Measure.prod_apply (measurable_run_joint A (hS.prod hC)), ← lintegral_indicator hS]
  apply lintegral_congr
  intro s
  by_cases hs : s ∈ S
  · rw [Set.indicator_of_mem hs]
    rw [RandAlg.law, Measure.map_apply (measurable_run_slice A s) hC]
    congr 1
    ext x; simp [hs]
  · rw [Set.indicator_of_notMem hs]
    have he : Prod.mk s ⁻¹' ((fun u : (Fin n → X) × A.Ω => (u.1, A.run u.1 u.2)) ⁻¹'
        (S ×ˢ C)) = ∅ := by ext x; simp [hs]
    rw [he,measure_empty]

theorem joint_encoded_mass (A : RandAlg X Y n) (D : ProbabilityMeasure X)
    (a : FinObs X) (b : FinObs Y) (x₀ : X) (s : Fin n → a.code) (y : b.code) :
    jointLaw A D ((a.seeSample ⁻¹' {s}) ×ˢ (b.see ⁻¹' {y})) =
      ENNReal.ofReal (weight (obsPrior a D) s * coarseMass A a b D x₀ s y) := by
  have hS : MeasurableSet (a.seeSample ⁻¹' {s}) := by
    rw [a.sample_fiber]
    exact MeasurableSet.univ_pi (fun i => a.measurable_fiber (s i))
  have hW : 0 ≤ weight (obsPrior a D) s := weight_nonneg _ (fun _ => ENNReal.toReal_nonneg) _
  rw [joint_rect_formula A D hS (b.measurable_fiber y),
    restrict_sample_cell a D x₀ s, ENNReal.ofReal_mul hW]
  unfold averageMass coarseMass
  rw [lintegral_smul_measure,smul_eq_mul, ENNReal.ofReal_toReal]
  · rfl
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top (averageMass_le_one A (fillSample a D x₀ s) (b.see ⁻¹' {y}))

theorem sample_fiber_meas (a : FinObs X) (s : Fin n → a.code) :
    MeasurableSet (a.seeSample ⁻¹' {s}) := by
  rw [a.sample_fiber]
  exact MeasurableSet.univ_pi (fun i => a.measurable_fiber (s i))

theorem marginal_encoded_mass (A : RandAlg X Y n) (D : ProbabilityMeasure X)
    (a : FinObs X) (b : FinObs Y) (x₀ : X) (y : b.code) :
    ((jointLaw A D).map Prod.snd) (b.see ⁻¹' {y}) =
      ENNReal.ofReal (avg (obsPrior a D) (fun s => coarseMass A a b D x₀ s y)) := by
  let C := b.see ⁻¹' ({y} : Set b.code)
  let μ := jointLaw A D
  let o : FinObs ((Fin n → X) × Y) :=
    ⟨Fin n → a.code,inferInstance,fun u => a.seeSample u.1,fun i =>
      measurable_fst (sample_fiber_meas a i)⟩
  have hh : μ (Prod.snd ⁻¹' C) =
      ∑ s : Fin n → a.code, μ ((a.seeSample ⁻¹' {s}) ×ˢ C) := by
    have H := o.mass_univ (μ.restrict (Prod.snd ⁻¹' C))
    have hC : MeasurableSet ((Prod.snd : (Fin n → X) × Y → Y) ⁻¹' C) := measurable_snd (b.measurable_fiber y)
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at H
    rw [← H]
    apply Finset.sum_congr rfl
    intro s _
    rw [Measure.restrict_apply (o.measurable_fiber s)]
    rfl
  change Measure.map Prod.snd μ C = _
  rw [Measure.map_apply measurable_snd (b.measurable_fiber y),hh,avg_as_sum]
  have hN : ∀ s ∈ (Finset.univ : Finset (Fin n → a.code)),
      0 ≤ weight (obsPrior a D) s * coarseMass A a b D x₀ s y := fun s _ =>
    mul_nonneg (weight_nonneg _ (fun _ => ENNReal.toReal_nonneg) _) ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_sum_of_nonneg hN]
  exact Finset.sum_congr rfl (fun s _ => joint_encoded_mass A D a b x₀ s y)

theorem product_encoded_mass (A : RandAlg X Y n) (D : ProbabilityMeasure X)
    (a : FinObs X) (b : FinObs Y) (x₀ : X) (s : Fin n → a.code) (y : b.code) :
    productLaw A D ((a.seeSample ⁻¹' {s}) ×ˢ (b.see ⁻¹' {y})) =
      ENNReal.ofReal (weight (obsPrior a D) s *
        avg (obsPrior a D) (fun u => coarseMass A a b D x₀ u y)) := by
  have hW : 0 ≤ weight (obsPrior a D) s := weight_nonneg _ (fun _ => ENNReal.toReal_nonneg) _
  rw [productLaw,Measure.prod_prod, sample_cell_mass a D x₀ s, marginal_encoded_mass A D a b x₀ y,
    ENNReal.ofReal_mul hW]

theorem coarse_joint_real (A : RandAlg X Y n) (D : ProbabilityMeasure X)
    (a : FinObs X) (b : FinObs Y) (x₀ : X) (T : Finset ((Fin n → a.code) × b.code)) :
    (jointLaw A D).real (a.seeJoint b ⁻¹' (↑T : Set ((Fin n → a.code) × b.code))) =
      ∑ i ∈ T, weight (obsPrior a D) i.1 * coarseMass A a b D x₀ i.1 i.2 ∧
    (productLaw A D).real (a.seeJoint b ⁻¹' (↑T : Set ((Fin n → a.code) × b.code))) =
      ∑ i ∈ T, weight (obsPrior a D) i.1 *
        avg (obsPrior a D) (fun u => coarseMass A a b D x₀ u i.2) := by
  let o : FinObs ((Fin n → X) × Y) :=
    ⟨(Fin n → a.code) × b.code,inferInstance,a.seeJoint b,a.measurable_joint_fiber b⟩
  have part (μ : Measure ((Fin n → X) × Y)) [IsFiniteMeasure μ] :
      μ.real (a.seeJoint b ⁻¹' (↑T : Set ((Fin n → a.code) × b.code))) =
        ∑ i ∈ T, μ.real ((a.seeSample ⁻¹' {i.1}) ×ˢ (b.see ⁻¹' {i.2})) := by
    unfold Measure.real
    rw [show a.seeJoint b = o.see from rfl, o.mass_partition μ T,
      ENNReal.toReal_sum (fun i _ => measure_ne_top μ _)]
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    cases i; ext x; simp [o,FinObs.seeJoint]
  constructor
  · rw [part]
    apply Finset.sum_congr rfl
    intro i _
    rw [Measure.real,joint_encoded_mass A D a b x₀,ENNReal.toReal_ofReal]
    exact mul_nonneg (weight_nonneg _ (fun _ => ENNReal.toReal_nonneg) _) ENNReal.toReal_nonneg
  · rw [part]
    apply Finset.sum_congr rfl
    intro i _
    rw [Measure.real,product_encoded_mass A D a b x₀,ENNReal.toReal_ofReal]
    exact mul_nonneg (weight_nonneg _ (fun _ => ENNReal.toReal_nonneg) _)
      (avg_nonneg _ (fun _ => ENNReal.toReal_nonneg) _ (fun _ => ENNReal.toReal_nonneg))

theorem general_rho_maxInfo {m : ℕ} (A : RandAlg X Y (m+1)) (D : ProbabilityMeasure X)
    {ρ δ : ℝ} (hr : 0 < ρ) (hr1 : ρ < 1/4) (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ ρ / Real.sqrt (8 * ((m+1:ℕ):ℝ) * Real.log (1/ρ)) * ρ^6 / ((m+1:ℕ):ℝ)^2)
    (hA : LocalDP A (ρ / Real.sqrt (8 * ((m+1:ℕ):ℝ) * Real.log (1/ρ))) δ) :
    MaxInfoLE A D (ρ^3) (3*ρ) := by
  classical
  have nhX : Nonempty X := by
    by_contra! h
    letI : IsEmpty X := h
    have hE : (Set.univ : Set X) = ∅ := by ext x; exact isEmptyElim x
    have hZ := measure_univ (μ:=(D:Measure X))
    rw [hE,measure_empty] at hZ
    exact zero_ne_one hZ
  let x₀ := Classical.choice nhX
  intro O hO
  have hf (s : Set ((Fin (m+1) → X) × Y)) (h : Coarse s) :
      (jointLaw A D).real s ≤ Real.exp (3*ρ)*(productLaw A D).real s + ρ^3 := by
    obtain ⟨a,b,T,rfl⟩ := h
    let V := T.toFinset
    have he : (↑V : Set ((Fin (m+1) → a.code) × b.code)) = T := Set.coe_toFinset T
    rw [← he]
    obtain ⟨hJ,hP⟩ := coarse_joint_real A D a b x₀ V
    rw [hJ,hP]
    exact finite_rho_privacy_bound _ (fun _ => ENNReal.toReal_nonneg) (obsPrior_norm a D)
      (Nat.succ_pos m) _ (coarseMass_norm A a b D x₀) hr hr1 hδ hδ1
      (coarseMass_valid A hA hδ a b D x₀) V
  have h := extend_coarse (jointLaw A D) (productLaw A D) (Real.exp_nonneg _) hf O hO
  apply (ENNReal.toReal_le_toReal (measure_ne_top (jointLaw A D) O) _).1
  · rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top (productLaw A D) O)) ENNReal.ofReal_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ ρ^3)]
    exact h
  · exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (productLaw A D) O), ENNReal.ofReal_ne_top⟩

end DPBridge

/- DPRhoExact -/
open MeasureTheory DPVerify
open scoped ENNReal

private theorem local_of_isDP {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} (A : RandAlg X Y n) {ε δ : ℝ} (he : 0 ≤ ε) (hA : IsDPAlg A ε δ) :
    DPBridge.LocalDP A ε δ := by
  classical
  intro s t j ht C hC
  by_cases hj : s j = t j
  · have hh : s = t := by
      funext i
      by_cases h : i = j
      · simpa [h] using hj
      · exact ht i h
    subst t
    have H : (1:ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr he)
    calc
      A.law s C = 1*A.law s C := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp ε)*A.law s C := by gcongr
      _ ≤ _ := le_self_add

  · exact hA s t ⟨j,hj,ht⟩ C hC

theorem solution :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧ ∃ K : ℝ, 0 < K ∧
      ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (m : ℕ), 0 < m →
      ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      ∀ δ : ℝ, 0 ≤ δ →
        δ ≤ ρ / Real.sqrt (8 * m * Real.log (1 / ρ)) * ρ ^ 6 / (m : ℝ) ^ 2 →
      ∀ A : RandAlg X Y m, IsDPAlg A (ρ / Real.sqrt (8 * m * Real.log (1 / ρ))) δ →
      ∀ D : ProbabilityMeasure X, MaxInfoLE A D (ρ ^ 3) (K * ρ) := by
  refine ⟨1/4, by norm_num, by norm_num, 3, by norm_num, ?_⟩
  intro X Y _ _ n hn ρ hr hr1 δ hδ hδ1 A hA D
  cases n with
  | zero => omega
  | succ m =>
    have hε : 0 ≤ ρ / Real.sqrt (8*(m.succ:ℝ)*Real.log (1/ρ)) := by positivity
    exact DPBridge.general_rho_maxInfo A D hr hr1 hδ hδ1 (local_of_isDP A hε hA)

#print axioms solution

-- Prove2me | solution 1 for MinimaxATE.Learnability.claim_5_4
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T03:43:33.046304+00:00
-- url     : https://prove2.me/submissions/11bee5bf-5852-4497-ab1b-300176486dc9

import Definitions.hex_ac.hex_3b.Def_MinimaxATE_Learnability_FatDims
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace MinimaxATE.Learnability
variable {I X : Type*} [Fintype I] [MeasurableSpace X] [MeasurableSingletonClass X]

noncomputable def lowerFiniteLaw {Z : Type*} [MeasurableSpace Z] (w : I → ℝ≥0∞) (e : I → Z) : Measure Z :=
  ∑ i, w i • Measure.dirac (e i)

theorem lowerFiniteLaw_map {Y : Type*} [MeasurableSpace Y]
    (w : I → ℝ≥0∞) (e : I → X) (f : X → Y) (hf : Measurable f) :
    (lowerFiniteLaw w e).map f = lowerFiniteLaw w (f ∘ e) := by
  unfold lowerFiniteLaw
  rw [Measure.map_finset_sum' hf.aemeasurable]
  simp [Measure.map_smul,Measure.map_dirac' hf]

theorem lowerFiniteLaw_univ (w : I → ℝ≥0∞) (e : I → X) :
    lowerFiniteLaw w e univ = ∑ i, w i := by
  rw [lowerFiniteLaw,Measure.finsetSum_apply]
  simp


end MinimaxATE.Learnability

section SignedProofPart0

open Set BartlettNN.Margin
open scoped BigOperators

namespace MinimaxATE.Learnability

def cornerPS (a d : ℝ) (s : Bool) : ℝ := a+pm s*d
def cornerMT (r e : ℝ) (t : Bool) : ℝ := r+pm t*e
def cornerH (e : ℝ) (t : Bool) : ℝ := (1+pm t)*e
def cornerV (a d r e : ℝ) (z : Bool × Bool) : Fin 4 → ℝ :=
  ![cornerPS a d z.1*cornerMT r e z.2,
    cornerPS a d z.1*(1-cornerMT r e z.2),
    (1-cornerPS a d z.1)*(r-e),
    (1-cornerPS a d z.1)*(1-r+e)]

def cornerA (a d θ : ℝ) (z : Bool × Bool) : ℝ :=
  if z.2 = !z.1 then θ*cornerPS a d (!z.1) else 0
def cornerB (a d θ : ℝ) (z : Bool × Bool) : ℝ :=
  if z.2 = z.1 then θ*cornerPS a d (!z.1) else 0

theorem corner_nonneg (a d θ : ℝ) (hθ : 0 ≤ θ) (hd : 0 ≤ d) (ha : d ≤ a)
    (z : Bool × Bool) : 0 ≤ cornerA a d θ z ∧ 0 ≤ cornerB a d θ z := by
  rcases z with ⟨s,t⟩
  have hm : 0 ≤ θ*(a-d) := mul_nonneg hθ (by linarith)
  have hp : 0 ≤ θ*(a+d) := mul_nonneg hθ (by linarith)
  cases s <;> cases t <;> simp [cornerA,cornerB,cornerPS,pm] <;> linarith

theorem corner_mass (a d θ : ℝ) :
    (∑ z, cornerA a d θ z) = 2*a*θ ∧ (∑ z, cornerB a d θ z) = 2*a*θ := by
  simp [Fintype.sum_prod_type,Fintype.sum_bool,cornerA,cornerB,cornerPS,pm]
  ring

theorem corner_observed (a d r e θ : ℝ) (i : Fin 4) :
    (∑ z, cornerA a d θ z * cornerV a d r e z i) =
    (∑ z, cornerB a d θ z * cornerV a d r e z i) := by
  fin_cases i <;>
    simp [Fintype.sum_prod_type,Fintype.sum_bool,cornerA,cornerB,cornerPS,cornerV,cornerMT,pm] <;>
    ring

theorem corner_gap (a d e θ : ℝ) :
    (∑ z : Bool × Bool, cornerA a d θ z * cornerH e z.2) -
    (∑ z : Bool × Bool, cornerB a d θ z * cornerH e z.2) = 4*θ*e*d := by
  simp [Fintype.sum_prod_type,Fintype.sum_bool,cornerA,cornerB,cornerPS,cornerH,pm]
  ring

theorem corner_mean (a d e θ : ℝ) (hθ : 0 ≤ θ) (hd : 0 ≤ d) (ha : d ≤ a) (he : 0 ≤ e) :
    (∑ z : Bool × Bool, cornerA a d θ z * cornerH e z.2) ≤ 4*a*e*θ ∧
    (∑ z : Bool × Bool, cornerB a d θ z * cornerH e z.2) ≤ 4*a*e*θ := by
  simp [Fintype.sum_prod_type,Fintype.sum_bool,cornerA,cornerB,cornerPS,cornerH,pm]
  constructor <;> nlinarith only [mul_nonneg (mul_nonneg hθ he) (show 0 ≤ a-d by linarith),
    mul_nonneg (mul_nonneg hθ he) (show 0 ≤ a+d by linarith)]

end MinimaxATE.Learnability
end SignedProofPart0

section SignedProofPart1

open Set BartlettNN.Margin MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace MinimaxATE.Learnability

def cornerWhole (a d θ : ℝ) (b : Bool) (z : Bool × Bool) : ℝ :=
  (if b then cornerA a d θ z else cornerB a d θ z) +
    if z = (false,false) then 1-2*a*θ else 0

noncomputable def cornerMix (a d θ w : ℝ) (b : Bool) (z : Bool × Bool) : ℝ :=
  |w| * cornerWhole a d θ (if 0 ≤ w then b else !b) z

theorem cornerWhole_mass (a d θ : ℝ) (b : Bool) : ∑ z, cornerWhole a d θ b z = 1 := by
  simp only [cornerWhole,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  cases b <;> simp only [Bool.false_eq_true,Bool.true_eq,if_false,if_true, (corner_mass a d θ).1,
    (corner_mass a d θ).2] <;> ring

theorem cornerWhole_nonneg (a d θ : ℝ) (b : Bool) (z : Bool × Bool)
    (hθ : 0 ≤ θ) (hd : 0 ≤ d) (ha : d ≤ a) (hm : 2*a*θ ≤ 1) :
    0 ≤ cornerWhole a d θ b z := by
  have HC := corner_nonneg a d θ hθ hd ha z
  unfold cornerWhole
  apply add_nonneg
  · cases b <;> simp_all
  · split <;> linarith

theorem cornerMix_mass (a d θ w : ℝ) (b : Bool) : ∑ z, cornerMix a d θ w b z = |w| := by
  simp [cornerMix,← Finset.mul_sum,cornerWhole_mass]

theorem cornerMix_nonneg (a d θ w : ℝ) (b : Bool) (z : Bool × Bool)
    (hθ : 0 ≤ θ) (hd : 0 ≤ d) (ha : d ≤ a) (hm : 2*a*θ ≤ 1) :
    0 ≤ cornerMix a d θ w b z := mul_nonneg (abs_nonneg _) (cornerWhole_nonneg _ _ _ _ _ hθ hd ha hm)

theorem cornerWhole_diff (a d θ : ℝ) (z : Bool × Bool) :
    cornerWhole a d θ true z - cornerWhole a d θ false z =
      cornerA a d θ z - cornerB a d θ z := by simp [cornerWhole]

theorem cornerMix_diff (a d θ w : ℝ) (z : Bool × Bool) :
    cornerMix a d θ w true z - cornerMix a d θ w false z =
      w*(cornerA a d θ z - cornerB a d θ z) := by
  unfold cornerMix
  by_cases hw : 0 ≤ w
  · simp only [hw,if_true,abs_of_nonneg hw,← mul_sub,cornerWhole_diff]
  · simp only [hw,if_false,Bool.not_true,Bool.not_false,abs_of_neg (lt_of_not_ge hw),← mul_sub]
    rw [show cornerWhole a d θ false z - cornerWhole a d θ true z =
      -(cornerWhole a d θ true z-cornerWhole a d θ false z) by ring,cornerWhole_diff]
    ring

theorem cornerMix_linear (a d θ w : ℝ) (f : Bool × Bool → ℝ) :
    (∑ z, cornerMix a d θ w true z*f z) - (∑ z, cornerMix a d θ w false z*f z) =
      w*((∑ z, cornerA a d θ z*f z) - (∑ z, cornerB a d θ z*f z)) := by
  simp only [← Finset.sum_sub_distrib,← sub_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [cornerMix_diff]
  ring

theorem cornerWhole_mean (a d e θ : ℝ) (b : Bool)
    (hθ : 0 ≤ θ) (hd : 0 ≤ d) (ha : d ≤ a) (he : 0 ≤ e) :
    ∑ z : Bool × Bool, cornerWhole a d θ b z * cornerH e z.2 ≤ 4*a*e*θ := by
  cases b
  · simpa [cornerWhole,Fintype.sum_prod_type,cornerH,pm] using
      (corner_mean a d e θ hθ hd ha he).2
  · simpa [cornerWhole,Fintype.sum_prod_type,cornerH,pm] using
      (corner_mean a d e θ hθ hd ha he).1

theorem cornerMix_mean (a d e θ w : ℝ) (b : Bool)
    (hθ : 0 ≤ θ) (hd : 0 ≤ d) (ha : d ≤ a) (he : 0 ≤ e) :
    ∑ z : Bool × Bool, cornerMix a d θ w b z * cornerH e z.2 ≤ |w| *(4*a*e*θ) := by
  simp only [cornerMix]
  simp_rw [show ∀ x y, (|w| * x) * y = |w| * (x*y) by intros; ring]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (cornerWhole_mean _ _ _ _ _ hθ hd ha he) (abs_nonneg _)

end MinimaxATE.Learnability
end SignedProofPart1

section SignedProofPart2

open Set BartlettNN.Margin MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace MinimaxATE.Learnability

theorem corner_moment_sum_difference {I : Type*} [Fintype I] (a d θ : ℝ)
    (q w : I → ℝ) (h : ℕ) (g : Bool × Bool → ℝ) :
    (∑ j, ∑ z, cornerMix a d θ (w j) true z*(q j ^ h*g z)) -
    (∑ j, ∑ z, cornerMix a d θ (w j) false z*(q j ^ h*g z)) =
    (∑ j, q j^h*w j) * ((∑ z, cornerA a d θ z*g z)-(∑ z, cornerB a d θ z*g z)) := by
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [show ∀ x y, x * (q j ^ h * y) = q j ^ h * (x * y) by intros; ring]
  simp only [← Finset.mul_sum,← mul_sub]
  rw [cornerMix_linear]
  ring

theorem corner_moment_degree_one (a d r e θ : ℝ) (α : Fin 4 → ℕ)
    (h : ∑ i, α i = 1) :
    (∑ z, cornerA a d θ z * ∏ i, cornerV a d r e z i ^ α i) =
    (∑ z, cornerB a d θ z * ∏ i, cornerV a d r e z i ^ α i) := by
  classical
  have E : ∃ i : Fin 4, α i = 1 ∧ ∀ j, j ≠ i → α j = 0 := by
    obtain ⟨i,hi⟩ : ∃ i : Fin 4, 0 < α i := by
      by_contra! hn
      have hz (i : Fin 4) : α i = 0 := by have := hn i; omega
      simp [hz] at h
    have H := Finset.single_le_sum (f := α) (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)
    have h1 : α i = 1 := by omega
    refine ⟨i,h1,fun j hj => ?_⟩
    have H2 := Finset.single_le_sum (f := α) (fun j _ => Nat.zero_le (α j))
      (s := Finset.univ.erase i) (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩)
    have E := Finset.sum_erase_add (s := Finset.univ) α (Finset.mem_univ i)
    omega
  obtain ⟨i,hi,rest⟩ := E
  have H (z : Bool × Bool) : (∏ j, cornerV a d r e z j ^ α j) = cornerV a d r e z i := by
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [rest j hj]) (by simp),hi,pow_one]
  simp_rw [H]
  exact corner_observed a d r e θ i

theorem corner_moment_all_observed {L : ℕ} (a d r e θ : ℝ) (q w : Fin L → ℝ)
    (hξ : ∀ h : ℕ, 2 ≤ h → h ≤ L → ∑ j, q j ^ h * w j = 0)
    (α : Fin 4 → ℕ) (hα : ∑ i, α i ≤ L) :
    (∑ j, ∑ z, cornerMix a d θ (w j) true z * ∏ i, (q j * cornerV a d r e z i)^α i) =
    (∑ j, ∑ z, cornerMix a d θ (w j) false z * ∏ i, (q j * cornerV a d r e z i)^α i) := by
  classical
  simp_rw [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  apply sub_eq_zero.mp
  rw [corner_moment_sum_difference]
  by_cases h0 : ∑ i, α i = 0
  · have H (i : Fin 4) : α i = 0 := by
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun j _ => Nat.zero_le (α j))
        (Finset.mem_univ i)).trans h0.le)
    simp [(corner_mass a d θ).1,(corner_mass a d θ).2,H]
  by_cases h1 : ∑ i, α i = 1
  · rw [corner_moment_degree_one a d r e θ α h1,sub_self,mul_zero]
  · rw [hξ _ (by omega) hα,zero_mul]

end MinimaxATE.Learnability
end SignedProofPart2

section SignedProofPart3

open Set BartlettNN.Margin MeasureTheory Filter
open scoped BigOperators ENNReal NNReal

namespace MinimaxATE.Learnability

theorem lowerFiniteLaw_integral {I X : Type*} [Fintype I] [MeasurableSpace X] [MeasurableSingletonClass X]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (x : I → X) (f : X → ℝ) :
    ∫ y, f y ∂lowerFiniteLaw (fun i => ENNReal.ofReal (w i)) x = ∑ i, w i * f (x i) := by
  rw [lowerFiniteLaw,integral_finsetSum_measure]
  · simp [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal,hw,smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure (by finiteness)

theorem lowerFiniteLaw_ae {I X : Type*} [Fintype I] [MeasurableSpace X] [MeasurableSingletonClass X]
    (w : I → ℝ≥0∞) (x : I → X) {E : Set X} (hE : MeasurableSet E)
    (hx : ∀ i, x i ∈ E) :
    ∀ᵐ y ∂lowerFiniteLaw w x, y ∈ E := by
  rw [ae_iff]
  change lowerFiniteLaw w x Eᶜ = 0
  rw [lowerFiniteLaw,Measure.finsetSum_apply]
  simp [Measure.dirac_apply' _ hE.compl,hx]

variable {L : ℕ}

noncomputable def cornerLawW (a d θ : ℝ) (w : Fin L → ℝ) (b : Bool) :
    Option (Fin L × Bool × Bool) → ℝ
  | none => 1-∑ j, |w j|
  | some (j,z) => cornerMix a d θ (w j) b z

def cornerLawX (q : Fin L → ℝ) : Option (Fin L × Bool × Bool) → ℝ × Bool × Bool
  | none => (0,false,false)
  | some (j,z) => (q j,z)

theorem cornerLawW_nonneg (a d θ : ℝ) (w : Fin L → ℝ) (b : Bool)
    (hθ : 0 ≤ θ) (hd : 0 ≤ d) (ha : d ≤ a) (hm : 2*a*θ ≤ 1) (hw : ∑ j, |w j| ≤ 1) :
    ∀ j, 0 ≤ cornerLawW a d θ w b j := by
  intro j
  cases j with
  | none => exact sub_nonneg.mpr hw
  | some j => exact cornerMix_nonneg _ _ _ _ _ _ hθ hd ha hm

theorem cornerLawW_sum (a d θ : ℝ) (w : Fin L → ℝ) (b : Bool) :
    ∑ j, cornerLawW a d θ w b j = 1 := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [cornerLawW,cornerMix_mass]
  ring

noncomputable def cornerLawMeasure (a d θ : ℝ) (q w : Fin L → ℝ) (b : Bool) :
    Measure (ℝ × Bool × Bool) :=
  lowerFiniteLaw (fun j => ENNReal.ofReal (cornerLawW a d θ w b j)) (cornerLawX q)

theorem cornerLawMeasure_probability (a d θ : ℝ) (q w : Fin L → ℝ) (b : Bool)
    (hθ : 0 ≤ θ) (hd : 0 ≤ d) (ha : d ≤ a) (hm : 2*a*θ ≤ 1) (hw : ∑ j, |w j| ≤ 1) :
    IsProbabilityMeasure (cornerLawMeasure a d θ q w b) := by
  constructor
  rw [cornerLawMeasure,lowerFiniteLaw_univ,
    ← ENNReal.ofReal_sum_of_nonneg (fun j _ => cornerLawW_nonneg a d θ w b hθ hd ha hm hw j),
    cornerLawW_sum,ENNReal.ofReal_one]

theorem cornerLawMeasure_expectation (a d θ : ℝ) (q w : Fin L → ℝ) (b : Bool)
    (hθ : 0 ≤ θ) (hd : 0 ≤ d) (ha : d ≤ a) (hm : 2*a*θ ≤ 1) (hw : ∑ j, |w j| ≤ 1)
    (f : ℝ × Bool × Bool → ℝ) :
    ∫ y, f y ∂cornerLawMeasure a d θ q w b =
      (1-∑ j, |w j|)*f (0,false,false) + ∑ j, ∑ z, cornerMix a d θ (w j) b z * f (q j,z) := by
  rw [cornerLawMeasure,lowerFiniteLaw_integral _ (cornerLawW_nonneg a d θ w b hθ hd ha hm hw)]
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  rfl

end MinimaxATE.Learnability
end SignedProofPart3

section SignedProofPart4

open Set BartlettNN.Margin MeasureTheory Filter
open scoped BigOperators ENNReal NNReal

namespace MinimaxATE.Learnability

variable {L : ℕ}

theorem cornerLawMeasure_marginal (a d θ : ℝ) (q w : Fin L → ℝ) (b : Bool)
    (hθ : 0 ≤ θ) (hd : 0 ≤ d) (ha : d ≤ a) (hm : 2*a*θ ≤ 1) :
    (cornerLawMeasure a d θ q w b).map Prod.fst =
      ENNReal.ofReal (1-∑ j, |w j|) • Measure.dirac (0:ℝ) +
        lowerFiniteLaw (fun j => ENNReal.ofReal |w j|) q := by
  classical
  rw [cornerLawMeasure,lowerFiniteLaw_map _ _ _ measurable_fst]
  ext E he
  rw [lowerFiniteLaw,Measure.finsetSum_apply,Fintype.sum_option,Fintype.sum_prod_type,
    Measure.add_apply,lowerFiniteLaw,Measure.finsetSum_apply]
  simp only [Measure.smul_apply,smul_eq_mul,Function.comp_apply,cornerLawW,cornerLawX]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg
    (fun z _ => cornerMix_nonneg a d θ (w j) b z hθ hd ha hm),cornerMix_mass]

theorem cornerLawMeasure_support (a d θ : ℝ) (q w : Fin L → ℝ) (b : Bool)
    {U : ℝ} (hU : 0 ≤ U) (hq : ∀ j, q j ∈ Icc (0:ℝ) U) :
    ∀ᵐ z ∂cornerLawMeasure a d θ q w b, 0 ≤ z.1 ∧ z.1 ≤ U := by
  apply lowerFiniteLaw_ae _ _ (measurableSet_Icc.preimage measurable_fst)
  intro j
  cases j with
  | none => exact ⟨le_rfl,hU⟩
  | some j => exact hq j.1

theorem cornerLawMeasure_weightmean (a d θ : ℝ) (q w : Fin L → ℝ) (b : Bool)
    (hθ : 0 ≤ θ) (hd : 0 ≤ d) (ha : d ≤ a) (hm : 2*a*θ ≤ 1) (hw : ∑ j, |w j| ≤ 1) :
    ∫ z, z.1 ∂cornerLawMeasure a d θ q w b = ∑ j, q j * |w j| := by
  rw [cornerLawMeasure_expectation a d θ q w b hθ hd ha hm hw]
  simp only [mul_zero,zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul,cornerMix_mass,mul_comm]

end MinimaxATE.Learnability
end SignedProofPart4

section SignedProofPart5

open Set BartlettNN.Margin MeasureTheory Filter
open scoped BigOperators ENNReal NNReal

namespace MinimaxATE.Learnability

theorem signed_corners_claim54 (a d r e : ℝ) (ha : 0 < a) (hd : 0 ≤ d) (had : d ≤ a) (_had1 : a + d ≤ 1)
    (he : 0 ≤ e) (hre : e ≤ r) (hre1 : r + e ≤ 1)
    (u : ℝ) (hu : 0 < u) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγe : γ ≤ e)
    (L : ℕ) (_hL : 2 ≤ L) (A : ℝ) (_hA0 : A ≠ 0) (_hA : A < 4)
    (hξ : ∃ q w : Fin L → ℝ, (∀ j, q j ∈ Set.Icc u ((L : ℝ) ^ 2 * u)) ∧ ∑ j, |w j| ≤ 1 ∧
      ∑ j, q j * |w j| = u ∧ ∑ j, q j * w j = u / A ∧
      ∀ h : ℕ, 2 ≤ h → h ≤ L → ∑ j, q j ^ h * w j = 0) :
    let ps : Bool → ℝ := fun s => a + pm s * d
    let mt : Bool → ℝ := fun t => r + pm t * e
    let hfun : ℝ × Bool × Bool → ℝ := fun w => (1 + pm w.2.2) * e
    let v : ℝ × Bool × Bool → Fin 4 → ℝ := fun w =>
      ![ps w.2.1 * mt w.2.2, ps w.2.1 * (1 - mt w.2.2), (1 - ps w.2.1) * (r - e),
        (1 - ps w.2.1) * (1 - r + e)]
    ∃ μp μm : Measure (ℝ × Bool × Bool), IsProbabilityMeasure μp ∧ IsProbabilityMeasure μm ∧
      μp.map Prod.fst = μm.map Prod.fst ∧
      (∀ μ ∈ ({μp, μm} : Set (Measure (ℝ × Bool × Bool))),
        (∀ᵐ w ∂μ, 0 ≤ w.1 ∧ w.1 ≤ (L : ℝ) ^ 2 * u) ∧
        ∫ w, w.1 ∂μ = u ∧
        ∫ w, w.1 * hfun w ∂μ ≤ 2 * γ * u ∧
        ∫ w, w.1 * hfun w ^ 2 ∂μ ≤ 2 * γ * u) ∧
      (∫ w, w.1 * hfun w ∂μp) - ∫ w, w.1 * hfun w ∂μm = (2 * u * γ / A) * (d / a) ∧
      ∀ α : Fin 4 → ℕ, ∑ ℓ, α ℓ ≤ L →
        ∫ w, ∏ ℓ, (w.1 * v w ℓ) ^ (α ℓ) ∂μp = ∫ w, ∏ ℓ, (w.1 * v w ℓ) ^ (α ℓ) ∂μm := by
  obtain ⟨q,w,hq,hw,hmean,hsign,hξ⟩ := hξ
  let θ := γ/(2*e*a)
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have E : 4*a*e*θ = 2*γ := by
    by_cases h0 : e = 0
    · have hγ : γ = 0 := by linarith
      simp [θ,h0,hγ]
    · dsimp [θ]; field_simp <;> ring
  have hmass : 2*a*θ ≤ 1 := by
    by_cases h0 : e = 0
    · simp [θ,h0]
    · have hpos : 0 < e := lt_of_le_of_ne he (Ne.symm h0)
      by_contra! h
      have hh := mul_pos (sub_pos.mpr h) hpos
      nlinarith only [E,hγe,hh]
  let μ := cornerLawMeasure a d θ q w
  have hProb (b) := cornerLawMeasure_probability a d θ q w b hθ hd had hmass hw
  have hInt (b) (f : ℝ × Bool × Bool → ℝ) :=
    cornerLawMeasure_expectation a d θ q w b hθ hd had hmass hw f
  refine ⟨μ true,μ false,hProb true,hProb false,?_,?_,?_,?_⟩
  · rw [show μ true = cornerLawMeasure a d θ q w true from rfl,
      show μ false = cornerLawMeasure a d θ q w false from rfl,
      cornerLawMeasure_marginal _ _ _ _ _ _ hθ hd had hmass,
      cornerLawMeasure_marginal _ _ _ _ _ _ hθ hd had hmass]
  · have K (b : Bool) : (∀ᵐ z ∂μ b, 0 ≤ z.1 ∧ z.1 ≤ (L:ℝ)^2*u) ∧
          (∫ z, z.1 ∂μ b) = u ∧
          (∫ z, z.1 * cornerH e z.2.2 ∂μ b) ≤ 2*γ*u ∧
          (∫ z, z.1 * cornerH e z.2.2 ^ 2 ∂μ b) ≤ 2*γ*u := by
      have hq0 (j) : 0 ≤ q j := hu.le.trans (hq j).1
      have hFirst : (∫ z, z.1 * cornerH e z.2.2 ∂μ b) ≤ 2*γ*u := by
        change (∫ z, z.1 * cornerH e z.2.2 ∂cornerLawMeasure a d θ q w b) ≤ _
        rw [hInt b (fun z => z.1*cornerH e z.2.2)]
        simp only [zero_mul,mul_zero,zero_add]
        have HH (j : Fin L) :
            (∑ z, cornerMix a d θ (w j) b z * (q j * cornerH e z.2)) ≤
              (q j*|w j|)*(2*γ) := by
          simp_rw [show ∀ x y, x * (q j*y) = q j*(x*y) by intros; ring]
          rw [← Finset.mul_sum,mul_assoc,← E]
          exact mul_le_mul_of_nonneg_left (cornerMix_mean _ _ _ _ _ _ hθ hd had he) (hq0 j)
        exact (Finset.sum_le_sum (fun j _ => HH j)).trans (by rw [← Finset.sum_mul,hmean]; nlinarith)
      refine ⟨cornerLawMeasure_support _ _ _ _ _ _ (by positivity) (fun j => ⟨hq0 j,(hq j).2⟩),
        (cornerLawMeasure_weightmean _ _ _ _ _ _ hθ hd had hmass hw).trans hmean,hFirst,?_⟩
      have hbnd (t : Bool) : cornerH e t ^ 2 ≤ cornerH e t := by
        cases t <;> norm_num [cornerH,pm]
        nlinarith only [mul_nonneg he (show 0 ≤ 1-2*e by linarith)]
      calc
        _ ≤ (∫ z, z.1 * cornerH e z.2.2 ∂μ b) := by
          change (∫ z, z.1 * cornerH e z.2.2 ^ 2 ∂cornerLawMeasure a d θ q w b) ≤
            ∫ z, z.1 * cornerH e z.2.2 ∂cornerLawMeasure a d θ q w b
          rw [hInt b (fun z => z.1*cornerH e z.2.2^2),hInt b (fun z => z.1*cornerH e z.2.2)]
          simp only [zero_mul,mul_zero,zero_add]
          exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbnd z.2) (hq0 j))
              (cornerMix_nonneg _ _ _ _ _ _ hθ hd had hmass)
        _ ≤ 2*γ*u := hFirst
    intro ν hν
    simp only [mem_insert_iff,mem_singleton_iff] at hν
    rcases hν with rfl|rfl
    · exact K true
    · exact K false
  · change (∫ z, z.1 * cornerH e z.2.2 ∂cornerLawMeasure a d θ q w true) -
      (∫ z, z.1 * cornerH e z.2.2 ∂cornerLawMeasure a d θ q w false) = _
    rw [hInt true (fun z => z.1*cornerH e z.2.2),hInt false (fun z => z.1*cornerH e z.2.2)]
    simp only [zero_mul,mul_zero,zero_add]
    have H := corner_moment_sum_difference a d θ q w 1 (fun z => cornerH e z.2)
    simp only [pow_one] at H
    rw [H,corner_gap]
    rw [hsign]
    have F : 4*θ*e*d = (2*γ)*(d/a) := by
      rw [← mul_div_assoc (2*γ) d a]
      apply (eq_div_iff ha.ne').2
      nlinarith only [congrArg (fun x : ℝ => x*d) E]
    rw [F]
    ring
  · intro α hα
    change (∫ z, ∏ i, (z.1*cornerV a d r e z.2 i)^α i ∂cornerLawMeasure a d θ q w true) =
      (∫ z, ∏ i, (z.1*cornerV a d r e z.2 i)^α i ∂cornerLawMeasure a d θ q w false)
    rw [hInt true (fun z => ∏ i, (z.1*cornerV a d r e z.2 i)^α i),
      hInt false (fun z => ∏ i, (z.1*cornerV a d r e z.2 i)^α i)]
    rw [corner_moment_all_observed _ _ _ _ _ _ _ hξ α hα]

end MinimaxATE.Learnability
end SignedProofPart5


open MinimaxATE.Learnability BartlettNN.Margin

theorem solution (a d r e : ℝ) (ha : 0 < a) (hd : 0 ≤ d) (had : d ≤ a) (_had1 : a + d ≤ 1)
    (he : 0 ≤ e) (hre : e ≤ r) (hre1 : r + e ≤ 1)
    (u : ℝ) (hu : 0 < u) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγe : γ ≤ e)
    (L : ℕ) (_hL : 2 ≤ L) (A : ℝ) (_hA0 : A ≠ 0) (_hA : A < 4)
    (hξ : ∃ q w : Fin L → ℝ, (∀ j, q j ∈ Set.Icc u ((L : ℝ) ^ 2 * u)) ∧ ∑ j, |w j| ≤ 1 ∧
      ∑ j, q j * |w j| = u ∧ ∑ j, q j * w j = u / A ∧
      ∀ h : ℕ, 2 ≤ h → h ≤ L → ∑ j, q j ^ h * w j = 0) :
    let ps : Bool → ℝ := fun s => a + pm s * d
    let mt : Bool → ℝ := fun t => r + pm t * e
    let hfun : ℝ × Bool × Bool → ℝ := fun w => (1 + pm w.2.2) * e
    let v : ℝ × Bool × Bool → Fin 4 → ℝ := fun w =>
      ![ps w.2.1 * mt w.2.2, ps w.2.1 * (1 - mt w.2.2), (1 - ps w.2.1) * (r - e),
        (1 - ps w.2.1) * (1 - r + e)]
    ∃ μp μm : Measure (ℝ × Bool × Bool), IsProbabilityMeasure μp ∧ IsProbabilityMeasure μm ∧
      μp.map Prod.fst = μm.map Prod.fst ∧
      (∀ μ ∈ ({μp, μm} : Set (Measure (ℝ × Bool × Bool))),
        (∀ᵐ w ∂μ, 0 ≤ w.1 ∧ w.1 ≤ (L : ℝ) ^ 2 * u) ∧
        ∫ w, w.1 ∂μ = u ∧
        ∫ w, w.1 * hfun w ∂μ ≤ 2 * γ * u ∧
        ∫ w, w.1 * hfun w ^ 2 ∂μ ≤ 2 * γ * u) ∧
      (∫ w, w.1 * hfun w ∂μp) - ∫ w, w.1 * hfun w ∂μm = (2 * u * γ / A) * (d / a) ∧
      ∀ α : Fin 4 → ℕ, ∑ ℓ, α ℓ ≤ L →
        ∫ w, ∏ ℓ, (w.1 * v w ℓ) ^ (α ℓ) ∂μp = ∫ w, ∏ ℓ, (w.1 * v w ℓ) ^ (α ℓ) ∂μm :=
  signed_corners_claim54 a d r e ha hd had _had1 he hre hre1 u hu γ hγ0 hγe L _hL A _hA0 _hA hξ

#print axioms solution

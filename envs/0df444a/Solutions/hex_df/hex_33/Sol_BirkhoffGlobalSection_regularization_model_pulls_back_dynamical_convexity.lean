-- Prove2me | solution 1 for BirkhoffGlobalSection.regularization_model_pulls_back_dynamical_convexity
-- status  : ACCEPTED   (prove)
-- author  : @arleee
-- created : 2026-12-04T16:23:20.721584+00:00
-- url     : https://prove2.me/submissions/c0e58225-8db3-4957-9aa4-849fbb751e24

import Definitions.hex_0b.hex_7f.Def_BirkhoffGlobalSection_DynamicalConvexity
import Definitions.hex_6f.hex_da.Def_BirkhoffGlobalSection_RegularizationModel
import Definitions.hex_9e.hex_fb.Def_BirkhoffGlobalSection_TransverseHopf
import Theorems.hex_e0.hex_c0.Thm_BirkhoffGlobalSection_left_energy_component_geometry
import Theorems.hex_5f.hex_72.Thm_BirkhoffGlobalSection_left_energy_component_smooth_radial_chart
import Theorems.hex_6e.hex_65.Thm_BirkhoffGlobalSection_left_energy_component_radial_derivative_pos
import Mathlib

-- ===== part A =====

open BirkhoffGlobalSection

namespace RegPull

noncomputable section

/-! ## Part A: algebra of the quaternionic frame -/

def dot4 (a b : Phase) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3

lemma dotProduct_eq (a b : Phase) : a ⬝ᵥ b = dot4 a b := by
  simp [dotProduct, Fin.sum_univ_four, dot4]

def vI (g : Phase) : Phase := ![g 2, g 3, -g 0, -g 1]
def vJ (g : Phase) : Phase := ![g 1, -g 0, -g 3, g 2]
def vK (g : Phase) : Phase := ![-g 3, g 2, -g 1, g 0]

lemma frame_one (g : Phase) : TangentialHessian.frame g 1 = vJ g := by
  ext i; fin_cases i <;>
    simp [TangentialHessian.frame, TangentialHessian.qJ, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, vJ]

lemma frame_two (g : Phase) : TangentialHessian.frame g 2 = vK g := by
  ext i; fin_cases i <;>
    simp [TangentialHessian.frame, TangentialHessian.qK, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, vK]

/-- Frame coordinates as an explicit pair of dot products. -/
def fc (g w : Phase) : Plane := ![dot4 w (vJ g), dot4 w (vK g)]

lemma tfc_eq (g w : Phase) : transverseFrameCoordinates g w = fc g w := by
  simp [transverseFrameCoordinates, frame_one, frame_two, dotProduct_eq, fc]

lemma fc_add (g a b : Phase) : fc g (a + b) = fc g a + fc g b := by
  ext i; fin_cases i <;> simp [fc, dot4] <;> ring

lemma fc_smul (g a : Phase) (r : ℝ) : fc g (r • a) = r • fc g a := by
  ext i; fin_cases i <;> simp [fc, dot4] <;> ring

lemma fc_vI (g : Phase) : fc g (vI g) = 0 := by
  ext i; fin_cases i <;> simp [fc, dot4, vI, vJ, vK] <;> ring

lemma fc_smul_vI (g : Phase) (r : ℝ) : fc g (r • vI g) = 0 := by
  rw [fc_smul, fc_vI, smul_zero]

def nsq (g : Phase) : ℝ := dot4 g g

lemma nsq_pos {g : Phase} (hg : g ≠ 0) : 0 < nsq g := by
  have : ¬ (g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 0 ∧ g 3 = 0) := by
    rintro ⟨h0, h1, h2, h3⟩; apply hg; ext i; fin_cases i <;> simp [h0, h1, h2, h3]
  simp only [nsq, dot4]
  by_contra hle; push Not at hle
  apply this
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (g 0), sq_nonneg (g 1), sq_nonneg (g 2),
    sq_nonneg (g 3)]

/-- Orthogonal decomposition in the quaternionic frame. -/
lemma decomp (g w : Phase) :
    nsq g • w = dot4 w g • g + dot4 w (vI g) • vI g + dot4 w (vJ g) • vJ g
      + dot4 w (vK g) • vK g := by
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> simp [nsq, dot4, vI, vJ, vK] <;> ring

/-- The section of the frame coordinates on the transverse plane. -/
def sec (g : Phase) (c : Plane) : Phase := (nsq g)⁻¹ • (c 0 • vJ g + c 1 • vK g)

lemma dot4_add_left (a b c : Phase) : dot4 (a + b) c = dot4 a c + dot4 b c := by
  simp [dot4]; ring
lemma dot4_smul_left (r : ℝ) (a c : Phase) : dot4 (r • a) c = r * dot4 a c := by
  simp [dot4]; ring
lemma dot4_vJ_vJ (g : Phase) : dot4 (vJ g) (vJ g) = nsq g := by simp [dot4, vJ, nsq]; ring
lemma dot4_vK_vK (g : Phase) : dot4 (vK g) (vK g) = nsq g := by simp [dot4, vK, nsq]; ring
lemma dot4_vJ_vK (g : Phase) : dot4 (vJ g) (vK g) = 0 := by simp [dot4, vJ, vK]; ring
lemma dot4_vK_vJ (g : Phase) : dot4 (vK g) (vJ g) = 0 := by simp [dot4, vJ, vK]; ring

lemma fc_sec {g : Phase} (hg : g ≠ 0) (c : Plane) : fc g (sec g c) = c := by
  have h := (nsq_pos hg).ne'
  have e0 : dot4 (sec g c) (vJ g) = c 0 := by
    rw [sec, dot4_smul_left, dot4_add_left, dot4_smul_left, dot4_smul_left, dot4_vJ_vJ, dot4_vK_vJ,
      mul_zero, add_zero, mul_comm (c 0), ← mul_assoc, inv_mul_cancel₀ h, one_mul]
  have e1 : dot4 (sec g c) (vK g) = c 1 := by
    rw [sec, dot4_smul_left, dot4_add_left, dot4_smul_left, dot4_smul_left, dot4_vK_vK, dot4_vJ_vK,
      mul_zero, zero_add, mul_comm (c 1), ← mul_assoc, inv_mul_cancel₀ h, one_mul]
  ext i; fin_cases i
  · simpa [fc] using e0
  · simpa [fc] using e1

lemma sec_fc_eq (g w : Phase) :
    sec g (fc g w) = (nsq g)⁻¹ • (dot4 w (vJ g) • vJ g + dot4 w (vK g) • vK g) := by
  simp [sec, fc]

/-- A tangent vector equals its frame section plus a multiple of the Hamiltonian direction. -/
lemma tangent_split {g w : Phase} (hg : g ≠ 0) (hw : dot4 w g = 0) :
    w = ((nsq g)⁻¹ * dot4 w (vI g)) • vI g + sec g (fc g w) := by
  have h := (nsq_pos hg).ne'
  have hd := decomp g w
  rw [hw, zero_smul, zero_add] at hd
  have : w = (nsq g)⁻¹ • (nsq g • w) := by rw [smul_smul, inv_mul_cancel₀ h, one_smul]
  conv_lhs => rw [this, hd]
  rw [sec_fc_eq]
  module

/-- Vanishing frame coordinates on the tangent space force the Hamiltonian direction. -/
lemma fc_eq_zero_iff {g w : Phase} (hg : g ≠ 0) (hw : dot4 w g = 0) :
    fc g w = 0 ↔ ∃ r : ℝ, w = r • vI g := by
  constructor
  · intro h
    refine ⟨(nsq g)⁻¹ * dot4 w (vI g), ?_⟩
    have := tangent_split hg hw
    rw [h] at this
    simpa [sec] using this
  · rintro ⟨r, rfl⟩; exact fc_smul_vI g r

lemma dot4_vI_self (g : Phase) : dot4 (vI g) g = 0 := by simp [dot4, vI]; ring

lemma dot4_vJ_self (g : Phase) : dot4 (vJ g) g = 0 := by simp [dot4, vJ]; ring

lemma dot4_vK_self (g : Phase) : dot4 (vK g) g = 0 := by simp [dot4, vK]; ring

lemma dot4_sec (g : Phase) (c : Plane) : dot4 (sec g c) g = 0 := by
  simp [sec, dot4, vJ, vK]; ring

/-- The symplectic form on the tangent space is minus the frame determinant over `|g|²`. -/
lemma omega_tangent (g a b : Phase) (ha : dot4 a g = 0) (hb : dot4 b g = 0) :
    nsq g * phaseSymplecticForm a b = -(fc g a 0 * fc g b 1 - fc g a 1 * fc g b 0) := by
  have key : nsq g * phaseSymplecticForm a b + (fc g a 0 * fc g b 1 - fc g a 1 * fc g b 0) =
      (-b 0 * g 2 - b 1 * g 3 + b 2 * g 0 + b 3 * g 1) * dot4 a g +
        (a 0 * g 2 + a 1 * g 3 - a 2 * g 0 - a 3 * g 1) * dot4 b g := by
    simp [nsq, phaseSymplecticForm, fc, dot4, vJ, vK]; ring
  rw [ha, hb] at key; linarith

/-- The Hamiltonian vector field is `I` applied to the gradient. -/
lemma hvf_eq (F : Phase → ℝ) (p : Phase) :
    hamiltonianVectorField F p = vI (TangentialHessian.grad F p) := by
  ext i; fin_cases i <;> simp [hamiltonianVectorField, vI, TangentialHessian.grad]

lemma vec_expand (w : Phase) :
    w = w 0 • coordinateVector 0 + w 1 • coordinateVector 1 + w 2 • coordinateVector 2
      + w 3 • coordinateVector 3 := by
  ext i; fin_cases i <;> simp [coordinateVector]

/-- A linear functional is the dot product with its gradient vector. -/
lemma clm_apply_eq_dot (L : Phase →L[ℝ] ℝ) (w : Phase) :
    L w = dot4 (fun i => L (coordinateVector i)) w := by
  conv_lhs => rw [vec_expand w]
  simp [map_add, map_smul, dot4]; ring

lemma fderiv_apply_eq_dot (F : Phase → ℝ) (p w : Phase) :
    fderiv ℝ F p w = dot4 (TangentialHessian.grad F p) w := by
  rw [clm_apply_eq_dot]; rfl

lemma dot4_comm (a b : Phase) : dot4 a b = dot4 b a := by simp [dot4]; ring

end

end RegPull

-- ===== part C =====

open MeasureTheory intervalIntegral Set Filter Topology
open scoped Interval

namespace RegPull

noncomputable section

/-! ## Part C: linear ODEs — global existence (Picard series) and uniqueness (Gronwall) -/

section Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]


/-- Picard iterates of `Y' = A Y`, `Y 0 = 1`. -/
def picardTerm (A : ℝ → (E →L[ℝ] E)) : ℕ → ℝ → (E →L[ℝ] E)
  | 0 => fun _ => 1
  | n + 1 => fun t => ∫ s in (0:ℝ)..t, A s * picardTerm A n s


lemma picardTerm_continuous {A : ℝ → (E →L[ℝ] E)} (hA : Continuous A) (n : ℕ) : Continuous (picardTerm A n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hc : Continuous fun s => A s * picardTerm A n s := hA.mul ih
    exact continuous_iff_continuousAt.2 fun t =>
      ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt).continuousAt

lemma picardTerm_hasDerivAt {A : ℝ → (E →L[ℝ] E)} (hA : Continuous A) (n : ℕ) (t : ℝ) :
    HasDerivAt (picardTerm A (n + 1)) (A t * picardTerm A n t) t := by
  have hc : Continuous fun s => A s * picardTerm A n s := hA.mul (picardTerm_continuous hA n)
  exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt

lemma picardTerm_bound {A : ℝ → (E →L[ℝ] E)} (hA : Continuous A) {R C : ℝ} (hC : 0 ≤ C)
    (hAC : ∀ s, |s| ≤ R → ‖A s‖ ≤ C) (n : ℕ) :
    ∀ t, |t| ≤ R → ‖picardTerm A n t‖ ≤ C ^ n * |t| ^ n / n.factorial := by
  induction n with
  | zero =>
    intro t _
    simp only [picardTerm, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    intro t ht
    have hint : IntervalIntegrable (fun s : ℝ => C ^ (n + 1) * |s| ^ n / n.factorial) volume 0 t :=
      (by fun_prop : Continuous fun s : ℝ => C ^ (n + 1) * |s| ^ n / n.factorial).intervalIntegrable _ _
    have key := intervalIntegral.norm_integral_le_abs_of_norm_le
      (f := fun s => A s * picardTerm A n s)
      (g := fun s : ℝ => C ^ (n + 1) * |s| ^ n / n.factorial) (a := 0) (b := t) (μ := volume)
      (by
        refine (ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall ?_)
        intro s hs
        rw [Set.mem_uIoc] at hs
        have hst : |s| ≤ |t| := by
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact abs_le.2 ⟨by linarith [abs_nonneg t], h2.trans (le_abs_self t)⟩
          · exact abs_le.2 ⟨by linarith [neg_abs_le t], by linarith [abs_nonneg t]⟩
        have hsR : |s| ≤ R := hst.trans ht
        calc ‖A s * picardTerm A n s‖ ≤ ‖A s‖ * ‖picardTerm A n s‖ := norm_mul_le _ _
          _ ≤ C * (C ^ n * |s| ^ n / n.factorial) :=
              mul_le_mul (hAC s hsR) (ih s hsR) (norm_nonneg _) hC
          _ = C ^ (n + 1) * |s| ^ n / n.factorial := by ring)
      hint
    simp only [picardTerm]
    refine key.trans (le_of_eq ?_)
    rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc]
    have hpos : ∀ s : ℝ, 0 ≤ C ^ (n + 1) * |s| ^ n / n.factorial := fun s => by positivity
    rw [abs_of_nonneg (MeasureTheory.integral_nonneg hpos)]
    have e1 : (∫ s in Ι 0 t, C ^ (n + 1) * |s| ^ n / (n.factorial : ℝ)) =
        C ^ (n + 1) / n.factorial * ∫ s in Ι 0 t, |s - 0| ^ n := by
      rw [← MeasureTheory.integral_const_mul]; congr 1; ext s; simp; ring
    rw [e1, integral_pow_abs_sub_uIoc, sub_zero, Nat.factorial_succ]
    push_cast
    field_simp

/-- Global existence of the fundamental solution of a linear ODE with continuous coefficients. -/
theorem linear_ode_exists {A : ℝ → (E →L[ℝ] E)} (hA : Continuous A) :
    ∃ Y : ℝ → (E →L[ℝ] E), Y 0 = 1 ∧ ∀ t, HasDerivAt Y (A t * Y t) t := by
  refine ⟨fun t => ∑' n, picardTerm A n t, ?_, ?_⟩
  · show ∑' n, picardTerm A n 0 = 1
    rw [tsum_eq_single 0]
    · rfl
    · intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp [picardTerm]
  · intro t
    set R := |t| + 1
    obtain ⟨C0, hC0⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      hA.continuousOn
    set C := max C0 0
    have hC : 0 ≤ C := le_max_right _ _
    have hAC : ∀ s, |s| ≤ R → ‖A s‖ ≤ C := fun s hs =>
      (hC0 s ⟨by linarith [neg_abs_le s], le_of_abs_le hs⟩).trans (le_max_left _ _)
    have hbound := picardTerm_bound hA hC hAC
    -- derivative bounds on the open set `(-R, R)`
    set u : ℕ → ℝ := fun n => C * (C ^ n * R ^ n / n.factorial)
    have hu : Summable u := by
      have := (Real.summable_pow_div_factorial (C * R)).mul_left C
      refine this.congr fun n => ?_
      simp only [u]; ring
    let g' : ℕ → ℝ → (E →L[ℝ] E) := fun n s => match n with
      | 0 => 0
      | m + 1 => A s * picardTerm A m s
    have hg : ∀ n s, s ∈ Ioo (-R) R → HasDerivAt (picardTerm A n) (g' n s) s := by
      intro n s _
      cases n with
      | zero => simpa [g', picardTerm] using hasDerivAt_const s (1 : (E →L[ℝ] E))
      | succ m => exact picardTerm_hasDerivAt hA m s
    have hg' : ∀ n s, s ∈ Ioo (-R) R → ‖g' n s‖ ≤ u (n - 1) + (if n = 0 then 0 else 0) := by
      intro n s hs
      have hsR : |s| ≤ R := abs_le.2 ⟨hs.1.le, hs.2.le⟩
      cases n with
      | zero => simp [g', u]; positivity
      | succ m =>
        simp only [g', u, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero m), add_zero]
        calc ‖A s * picardTerm A m s‖ ≤ ‖A s‖ * ‖picardTerm A m s‖ := norm_mul_le _ _
          _ ≤ C * (C ^ m * |s| ^ m / m.factorial) :=
              mul_le_mul (hAC s hsR) (hbound m s hsR) (norm_nonneg _) hC
          _ ≤ C * (C ^ m * R ^ m / m.factorial) := by
              gcongr
    have hu' : Summable fun n => u (n - 1) + (if n = 0 then (0:ℝ) else 0) := by
      simp only [ite_self, add_zero]
      exact (summable_nat_add_iff 1).1 (by simpa using hu)
    have hsum0 : Summable fun n => picardTerm A n 0 := by
      apply summable_of_ne_finset_zero (s := {0})
      intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hn)
      simp [picardTerm]
    have hT : t ∈ Ioo (-R) R := ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    have hd := hasDerivAt_tsum_of_isPreconnected hu' isOpen_Ioo isPreconnected_Ioo hg hg'
      (y₀ := 0) ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩ hsum0 hT
    refine hd.congr_deriv ?_
    -- identify the derivative series
    have hsumt : Summable fun n => picardTerm A n t := by
      refine Summable.of_norm_bounded (g := fun n => C ^ n * |t| ^ n / n.factorial) ?_ ?_
      · have := Real.summable_pow_div_factorial (C * |t|)
        exact this.congr fun n => by ring
      · intro n; exact hbound n t (by linarith)
    have hsum' : Summable fun n => g' n t := by
      refine Summable.of_norm_bounded (g := fun n => u (n - 1) + (if n = 0 then (0:ℝ) else 0))
        hu' ?_
      intro n; exact hg' n t hT
    rw [hsum'.tsum_eq_zero_add]
    simp only [g', zero_add]
    rw [hsumt.tsum_mul_left]

end Existence

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma linear_ode_unique_pos {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {D : ℝ → E}
    (hD : ∀ t, HasDerivAt D (A t (D t)) t) (h0 : D 0 = 0) : ∀ t, 0 ≤ t → D t = 0 := by
  intro t ht
  obtain ⟨C0, hC0⟩ := (isCompact_Icc (a := 0) (b := t)).exists_bound_of_continuousOn
    hA.continuousOn
  have hDc : Continuous D := continuous_iff_continuousAt.2 fun s => (hD s).continuousAt
  refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := max C0 0)
    hDc.continuousOn (fun s _ => (hD s).hasDerivWithinAt) h0 ?_ t ⟨ht, le_rfl⟩
  intro s hs
  calc ‖A s (D s)‖ ≤ ‖A s‖ * ‖D s‖ := (A s).le_opNorm _
    _ ≤ max C0 0 * ‖D s‖ := by
      gcongr
      exact (hC0 s ⟨hs.1, hs.2.le⟩).trans (le_max_left _ _)

/-- Uniqueness for linear ODEs: a solution vanishing at `0` vanishes identically. -/
theorem linear_ode_unique {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {D : ℝ → E}
    (hD : ∀ t, HasDerivAt D (A t (D t)) t) (h0 : D 0 = 0) : ∀ t, D t = 0 := by
  intro t
  rcases le_total 0 t with ht | ht
  · exact linear_ode_unique_pos hA hD h0 t ht
  · -- reflect time
    have hA' : Continuous fun s => -A (-s) := (hA.comp continuous_neg).neg
    have hD' : ∀ s, HasDerivAt (fun s => D (-s)) ((-A (-s)) (D (-s))) s := by
      intro s
      have := (hD (-s)).scomp s (hasDerivAt_neg s)
      refine this.congr_deriv ?_
      simp
    have := linear_ode_unique_pos hA' hD' (by simpa using h0) (-t) (by linarith)
    simpa using this

end Uniqueness

end

end RegPull

-- ===== part E =====

open BirkhoffGlobalSection MeasureTheory Set

namespace RegPull

noncomputable section

/-! ## Part E: radial normalization, a point off the loop, and a path in `GL⁺(2)` -/

def sq4 (y : Phase) : ℝ := zNormSq y + wNormSq y

lemma sq4_eq (y : Phase) : sq4 y = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
  simp [sq4, zNormSq, wNormSq]; ring

lemma sq4_pos {y : Phase} (hy : y ≠ 0) : 0 < sq4 y := by
  rw [sq4_eq]
  by_contra h; push Not at h
  apply hy; ext i
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2),
    sq_nonneg (y 3)]

lemma sq4_smul (r : ℝ) (y : Phase) : sq4 (r • y) = r ^ 2 * sq4 y := by
  simp [sq4_eq]; ring

lemma rn_eq (y : Phase) : radialNormalize y = (Real.sqrt (sq4 y))⁻¹ • y := rfl

lemma rn_mem {y : Phase} (hy : y ≠ 0) : radialNormalize y ∈ unitThreeSphere := by
  show sq4 (radialNormalize y) = 1
  rw [rn_eq, sq4_smul, inv_pow, Real.sq_sqrt (sq4_pos hy).le, inv_mul_cancel₀ (sq4_pos hy).ne']

lemma rn_smul {u : Phase} (hu : u ∈ unitThreeSphere) {r : ℝ} (hr : 0 < r) :
    radialNormalize (r • u) = u := by
  have hu' : sq4 u = 1 := hu
  rw [rn_eq, sq4_smul, hu', mul_one, Real.sqrt_sq hr.le, smul_smul, inv_mul_cancel₀ hr.ne',
    one_smul]

lemma rn_unit {u : Phase} (hu : u ∈ unitThreeSphere) : radialNormalize u = u := by
  simpa using rn_smul hu one_pos

lemma ne_zero_of_mem_sphere {u : Phase} (hu : u ∈ unitThreeSphere) : u ≠ 0 := by
  rintro rfl; have : sq4 (0 : Phase) = 1 := hu; simp [sq4_eq] at this

lemma rn_differentiableAt {y : Phase} (hy : y ≠ 0) : DifferentiableAt ℝ radialNormalize y := by
  have hpos := sq4_pos hy
  have h1 : DifferentiableAt ℝ sq4 y := by
    unfold sq4 zNormSq wNormSq; fun_prop
  have h2 : DifferentiableAt ℝ (fun y => Real.sqrt (sq4 y)) y :=
    h1.sqrt hpos.ne'
  have h3 : DifferentiableAt ℝ (fun y => (Real.sqrt (sq4 y))⁻¹) y :=
    h2.inv (Real.sqrt_pos.2 hpos).ne'
  exact h3.smul differentiableAt_id

lemma rn_continuousAt {y : Phase} (hy : y ≠ 0) : ContinuousAt radialNormalize y :=
  (rn_differentiableAt hy).continuousAt

/-- A smooth curve on the round sphere misses some point of the sphere. -/
lemma exists_unit_off_curve {uh : ℝ → Phase} (hd : Differentiable ℝ uh) :
    ∃ q ∈ unitThreeSphere, ∀ t, uh t ≠ q := by
  -- the cone over the curve has Lebesgue measure zero
  let s : Submodule ℝ Phase :=
    LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2) ⊓
      LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)
  have hs : s ≠ ⊤ := by
    intro h
    have : coordinateVector 2 ∈ s := h ▸ Submodule.mem_top
    simp [s, coordinateVector] at this
  have hs0 : volume (s : Set Phase) = 0 := Measure.addHaar_submodule volume s hs
  let f : Phase → Phase := fun y => y 1 • uh (y 0)
  have hf : DifferentiableOn ℝ f (s : Set Phase) := by
    intro y _
    have h0 : DifferentiableAt ℝ (fun y : Phase => uh (y 0)) y :=
      (hd (y 0)).comp y (differentiableAt_apply 0 y)
    exact ((differentiableAt_apply 1 y).smul h0).differentiableWithinAt
  have himg : volume (f '' (s : Set Phase)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hf hs0
  have hne : (f '' (s : Set Phase))ᶜ.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    rw [h] at himg
    exact (Ne.symm (NeZero.ne' ((volume : Measure Phase) Set.univ))) himg
  obtain ⟨w, hw⟩ := hne
  have hw0 : w ≠ 0 := by
    rintro rfl; apply hw
    exact ⟨0, s.zero_mem, by simp [f]⟩
  refine ⟨radialNormalize w, rn_mem hw0, fun t ht => hw ?_⟩
  refine ⟨![t, Real.sqrt (sq4 w), 0, 0], ⟨by simp, by simp⟩, ?_⟩
  simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [ht, rn_eq, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 (sq4_pos hw0)).ne', one_smul]

/-! ### `GL⁺(2)` path -/

def det2 (a b : Plane) : ℝ := a 0 * b 1 - a 1 * b 0

def lin2 (a b : Plane) (c : Plane) : Plane := c 0 • a + c 1 • b

lemma lin2_eq_zero {a b c : Plane} (hd : det2 a b ≠ 0) (h : lin2 a b c = 0) : c = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [lin2] at h0 h1
  have e0 : c 0 * det2 a b = 0 := by simp only [det2]; linear_combination b 1 * h0 - b 0 * h1
  have e1 : c 1 * det2 a b = 0 := by simp only [det2]; linear_combination -a 1 * h0 + a 0 * h1
  ext i; fin_cases i
  · simpa using (mul_eq_zero.1 e0).resolve_right hd
  · simpa using (mul_eq_zero.1 e1).resolve_right hd

lemma lin2_sub_smul (a b c d : Plane) (r : ℝ) :
    lin2 a b c - r • lin2 a b d = lin2 a b (c - r • d) := by
  ext i; simp [lin2]; ring

def e0 : Plane := ![1, 0]
def e1 : Plane := ![0, 1]

lemma lin2_e (c : Plane) : lin2 e0 e1 c = c := by
  ext i; fin_cases i <;> simp [lin2, e0, e1]

def rot (θ : ℝ) (v : Plane) : Plane :=
  ![Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1]

lemma det2_rot (θ : ℝ) (a b : Plane) : det2 (rot θ a) (rot θ b) = det2 a b := by
  simp only [det2, rot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have := Real.sin_sq_add_cos_sq θ
  linear_combination (a 0 * b 1 - a 1 * b 0) * this

/-- Columns of a path in `GL⁺(2)` from the identity to a matrix of positive determinant. -/
lemma exists_glpath (A0 A1 : Plane) (hd : 0 < det2 A0 A1) :
    ∃ col0 col1 : ℝ → Plane, Continuous col0 ∧ Continuous col1 ∧
      col0 0 = e0 ∧ col1 0 = e1 ∧ col0 1 = A0 ∧ col1 1 = A1 ∧
      ∀ s ∈ Icc (0:ℝ) 1, 0 < det2 (col0 s) (col1 s) := by
  by_cases htr : 0 ≤ A0 0 + A1 1
  · refine ⟨fun s => (1 - s) • e0 + s • A0, fun s => (1 - s) • e1 + s • A1, by fun_prop,
      by fun_prop, by simp, by simp, by simp, by simp, ?_⟩
    intro s hs
    have hdet : det2 ((1 - s) • e0 + s • A0) ((1 - s) • e1 + s • A1) =
        (1 - s) ^ 2 + s * (1 - s) * (A0 0 + A1 1) + s ^ 2 * det2 A0 A1 := by
      simp [det2, e0, e1]; ring
    rw [hdet]
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst h; simp
    · have : 0 ≤ s * (1 - s) * (A0 0 + A1 1) := by
        apply mul_nonneg (mul_nonneg h.le (by linarith [hs.2])) htr
      have : 0 < s ^ 2 * det2 A0 A1 := by positivity
      nlinarith [sq_nonneg (1 - s)]
  · push Not at htr
    refine ⟨fun s => rot (Real.pi * s) ((1 - s) • e0 - s • A0),
      fun s => rot (Real.pi * s) ((1 - s) • e1 - s • A1), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold rot; fun_prop
    · unfold rot; fun_prop
    · ext i; fin_cases i <;> simp [rot, e0]
    · ext i; fin_cases i <;> simp [rot, e1]
    · ext i; fin_cases i <;> simp [rot]
    · ext i; fin_cases i <;> simp [rot]
    · intro s hs
      rw [det2_rot]
      have hdet : det2 ((1 - s) • e0 - s • A0) ((1 - s) • e1 - s • A1) =
          (1 - s) ^ 2 - s * (1 - s) * (A0 0 + A1 1) + s ^ 2 * det2 A0 A1 := by
        simp [det2, e0, e1]; ring
      rw [hdet]
      rcases eq_or_lt_of_le hs.1 with h | h
      · subst h; simp
      · have : 0 ≤ -(s * (1 - s) * (A0 0 + A1 1)) := by
          have : 0 ≤ s * (1 - s) := mul_nonneg h.le (by linarith [hs.2])
          nlinarith
        have : 0 < s ^ 2 * det2 A0 A1 := by positivity
        nlinarith [sq_nonneg (1 - s)]

end

end RegPull

-- ===== part F =====

open Set Complex

namespace RegPull

noncomputable section

/-! ## Part F: angle lifts and homotopy invariance of the rotation threshold -/

/-- A continuous real function on an interval taking integer values is constant. -/
lemma eq_of_continuousOn_int {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hint : ∀ t ∈ Icc a b, ∃ n : ℤ, f t = n) : f a = f b := by
  obtain ⟨na, hna⟩ := hint a ⟨le_rfl, hab⟩
  obtain ⟨nb, hnb⟩ := hint b ⟨hab, le_rfl⟩
  by_contra hne
  have hne' : na ≠ nb := by rintro rfl; exact hne (hna.trans hnb.symm)
  set y : ℝ := (na : ℝ) + (if na < nb then 1 / 2 else -1 / 2)
  have hy : y ∈ uIcc (f a) (f b) := by
    rw [hna, hnb]
    rcases lt_or_gt_of_ne hne' with h | h
    · have h' : (na : ℝ) + 1 ≤ nb := by exact_mod_cast h
      simp only [y, if_pos h]
      exact Set.mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
    · have h' : (nb : ℝ) + 1 ≤ na := by exact_mod_cast h
      simp only [y, if_neg (not_lt.2 h.le)]
      exact Set.mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
  have hf' : ContinuousOn f (uIcc a b) := by rwa [uIcc_of_le hab]
  obtain ⟨c, hc, hfc⟩ := intermediate_value_uIcc hf' hy
  rw [uIcc_of_le hab] at hc
  obtain ⟨nc, hnc⟩ := hint c hc
  rw [hnc] at hfc
  have h2 : (2 * nc : ℝ) = 2 * na + (if na < nb then 1 else -1) := by
    rw [hfc]; simp only [y]; split_ifs <;> ring
  split_ifs at h2
  · have : (2 * nc : ℤ) = 2 * na + 1 := by exact_mod_cast h2
    omega
  · have : (2 * nc : ℤ) = 2 * na + -1 := by exact_mod_cast h2
    omega

/-- Two continuous angle functions with the same direction have the same increment. -/
lemma incr_eq_of_exp_eq {θ₁ θ₂ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h₁ : ContinuousOn θ₁ (Icc a b)) (h₂ : ContinuousOn θ₂ (Icc a b))
    (h : ∀ t ∈ Icc a b, exp (θ₁ t * I) = exp (θ₂ t * I)) :
    θ₁ b - θ₁ a = θ₂ b - θ₂ a := by
  have key := eq_of_continuousOn_int (f := fun t => (θ₁ t - θ₂ t) / (2 * Real.pi)) hab
    ((h₁.sub h₂).div_const _) (by
      intro t ht
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h t ht)
      refine ⟨n, ?_⟩
      have := congrArg Complex.im hn
      simp at this
      field_simp
      linarith)
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  field_simp at key
  linarith

/-- Lifting a nonvanishing continuous complex function on `ℝ` through `exp`. -/
lemma exists_log_lift_real {b : ℝ → ℂ} (hb : Continuous b) (hb0 : ∀ s, b s ≠ 0) :
    ∃ L : ℝ → ℂ, Continuous L ∧ ∀ s, exp (L s) = b s := by
  let f : C(ℝ, {z : ℂ // z ≠ 0}) := ⟨fun s => ⟨b s, hb0 s⟩, by fun_prop⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0
    (Complex.log (b 0)) (by ext; simp [f, Complex.exp_log (hb0 0)])
  refine ⟨F, F.continuous, fun s => ?_⟩
  have := congrFun hF s
  simpa [f] using congrArg Subtype.val this

/-- Homotopy lifting through `exp` with a prescribed initial lift. -/
lemma exists_log_lift_homotopy {A : Type*} [TopologicalSpace A] (H : C(unitInterval × A, ℂ))
    (hH : ∀ p, H p ≠ 0) (f : C(A, ℂ)) (hf : ∀ a, exp (f a) = H (0, a)) :
    ∃ L : C(unitInterval × A, ℂ), (∀ p, exp (L p) = H p) ∧ ∀ a, L (0, a) = f a := by
  let H' : C(unitInterval × A, {z : ℂ // z ≠ 0}) := ⟨fun p => ⟨H p, hH p⟩, by fun_prop⟩
  have H0 : ∀ a, H' (0, a) = (fun z : ℂ => (⟨exp z, exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) (f a) := by
    intro a; ext; simp [H', hf]
  refine ⟨Complex.isCoveringMap_exp.liftHomotopy H' f H0, fun p => ?_,
    fun a => Complex.isCoveringMap_exp.liftHomotopy_zero H' f H0 a⟩
  have := congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H' f H0) p
  simpa [H'] using congrArg Subtype.val this

/-- The increment of a lift is a multiple of `2π` exactly when the endpoints point the same way. -/
lemma im_sub_mem_iff {L₀ L₁ : ℂ} :
    (∃ n : ℤ, (L₁ - L₀).im = 2 * Real.pi * n) ↔ ∃ r : ℝ, 0 < r ∧ exp L₁ = r * exp L₀ := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨Real.exp (L₁ - L₀).re, Real.exp_pos _, ?_⟩
    have : L₁ = ((L₁ - L₀).re : ℂ) + L₀ + n * (2 * Real.pi * I) := by
      rw [Complex.sub_im] at hn
      apply Complex.ext
      · simp
      · simp; linarith
    conv_lhs => rw [this]
    rw [exp_add, exp_add, ← Complex.ofReal_exp]
    have : exp (n * (2 * Real.pi * I)) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨n, rfl⟩
    rw [this, mul_one]
  · rintro ⟨r, hr, h⟩
    have h' : exp L₁ = exp ((Real.log r : ℂ) + L₀) := by
      rw [exp_add, ← Complex.ofReal_exp, Real.exp_log hr, h]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h'
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    simp [this]; ring

/-- Homotopy invariance of "rotation above one turn": if along a homotopy the endpoints point the
same way at one parameter exactly when they do at every parameter, then rotation strictly above
`2π` at the end of the homotopy forces rotation strictly above `2π` at its start. -/
lemma homotopy_transfer {A : Type*} [TopologicalSpace A] (a₀ a₁ : A) (L : C(unitInterval × A, ℂ))
    (Q : Prop)
    (hQ : ∀ lam : unitInterval, (∃ r : ℝ, 0 < r ∧ exp (L (lam, a₁)) = r * exp (L (lam, a₀))) ↔ Q)
    (h1 : 2 * Real.pi < (L (1, a₁) - L (1, a₀)).im) :
    2 * Real.pi < (L (0, a₁) - L (0, a₀)).im := by
  set g : ℝ → ℝ := fun s => (L (projIcc 0 1 zero_le_one s, a₁) - L (projIcc 0 1 zero_le_one s, a₀)).im
  have hg : Continuous g := by
    have hp : Continuous fun s : ℝ => (projIcc (0:ℝ) 1 zero_le_one s : unitInterval) := continuous_projIcc
    exact Complex.continuous_im.comp ((L.continuous.comp (hp.prodMk continuous_const)).sub
      (L.continuous.comp (hp.prodMk continuous_const)))
  have g0 : g 0 = (L (0, a₁) - L (0, a₀)).im := by simp [g]
  have g1 : g 1 = (L (1, a₁) - L (1, a₀)).im := by simp [g]
  have hmem : ∀ s : ℝ, (∃ n : ℤ, g s = 2 * Real.pi * n) ↔ Q := fun s => by
    rw [← hQ (projIcc 0 1 zero_le_one s)]; exact im_sub_mem_iff
  by_cases hq : Q
  · have := eq_of_continuousOn_int (f := fun s => g s / (2 * Real.pi)) zero_le_one
      (hg.div_const _).continuousOn (by
        intro t _
        obtain ⟨n, hn⟩ := (hmem t).2 hq
        exact ⟨n, by rw [hn]; field_simp⟩)
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have : g 0 = g 1 := by
      have h' := this
      field_simp at h'
      exact h'
    rw [← g0, this, g1]; exact h1
  · by_contra hle
    push Not at hle
    rw [← g0] at hle; rw [← g1] at h1
    obtain ⟨c, -, hc⟩ := intermediate_value_Icc zero_le_one hg.continuousOn ⟨hle, h1.le⟩
    exact hq ((hmem c).1 ⟨1, by rw [hc]; simp⟩)

end

end RegPull

-- ===== part H =====

open BirkhoffGlobalSection Set Complex

namespace RegPull

noncomputable section

/-! ## Part H: complex encoding of the plane -/

def toC (u : Plane) : ℂ := ⟨u 0, u 1⟩

lemma toC_re (u : Plane) : (toC u).re = u 0 := rfl
lemma toC_im (u : Plane) : (toC u).im = u 1 := rfl

lemma toC_injective : Function.Injective toC := by
  intro u w h
  have h0 := congrArg Complex.re h; have h1 := congrArg Complex.im h
  simp only [toC_re, toC_im] at h0 h1
  ext i; fin_cases i <;> simp [h0, h1]

lemma toC_eq_zero {u : Plane} : toC u = 0 ↔ u = 0 := by
  constructor
  · intro h; apply toC_injective; rw [h]; apply Complex.ext <;> simp [toC_re, toC_im]
  · rintro rfl; apply Complex.ext <;> simp [toC_re, toC_im]

lemma toC_smul (r : ℝ) (u : Plane) : toC (r • u) = (r : ℂ) * toC u := by
  apply Complex.ext <;> simp [toC_re, toC_im]

lemma toC_eq (u : Plane) : toC u = (u 0 : ℂ) + (u 1 : ℂ) * I := by
  apply Complex.ext <;> simp [toC_re, toC_im]

lemma toC_continuous : Continuous toC := by
  rw [show toC = fun u : Plane => (u 0 : ℂ) + (u 1 : ℂ) * I from funext toC_eq]
  fun_prop

lemma toC_polar (ρ θ : ℝ) :
    toC ![ρ * Real.cos θ, ρ * Real.sin θ] = (ρ : ℂ) * exp ((θ : ℂ) * I) := by
  apply Complex.ext
  · simp [toC_re, Complex.exp_re, ← Complex.ofReal_exp]
  · simp [toC_im, Complex.exp_im]

/-- Reading off a polar representation from a logarithm. -/
lemma polar_of_exp {u : Plane} {L : ℂ} (h : exp L = toC u) :
    u = ![Real.exp L.re * Real.cos L.im, Real.exp L.re * Real.sin L.im] := by
  apply toC_injective
  rw [toC_polar, ← h]
  conv_lhs => rw [← Complex.re_add_im L]
  rw [exp_add, ← Complex.ofReal_exp]

lemma exp_im_eq {L L' : ℂ} (h : exp L = exp L') :
    exp ((L.im : ℂ) * I) = exp ((L'.im : ℂ) * I) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have : L.im = L'.im + 2 * Real.pi * n := by
    have := congrArg Complex.im hn; simp at this; linarith
  rw [this]
  push_cast
  rw [add_mul, exp_add]
  have : exp (2 * (Real.pi : ℂ) * n * I) = 1 := by
    rw [Complex.exp_eq_one_iff]; exact ⟨n, by ring⟩
  rw [this, mul_one]

/-- Positivity of the endpoint relation through an injective linear map. -/
lemma endpoint_iff {a b : Plane} (hd : det2 a b ≠ 0) {L0 L1 : ℂ} {w0 w1 : Plane}
    (h0 : exp L0 = toC (lin2 a b w0)) (h1 : exp L1 = toC (lin2 a b w1)) :
    (∃ r : ℝ, 0 < r ∧ exp L1 = r * exp L0) ↔ ∃ r : ℝ, 0 < r ∧ w1 = r • w0 := by
  rw [h0, h1]
  constructor
  · rintro ⟨r, hr, h⟩
    refine ⟨r, hr, ?_⟩
    rw [← toC_smul] at h
    have h' := toC_injective h
    have : lin2 a b w1 - r • lin2 a b w0 = 0 := by rw [h']; simp
    rw [lin2_sub_smul] at this
    exact sub_eq_zero.1 (lin2_eq_zero hd this)
  · rintro ⟨r, hr, rfl⟩
    refine ⟨r, hr, ?_⟩
    rw [← toC_smul]; congr 1
    ext i; simp [lin2]; ring

end

end RegPull

-- ===== part B =====

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff

namespace RegPull

noncomputable section

/-! ## Part B: calculus on the selected component -/

section Component

lemma dot4_self_pos {y : Phase} (hy : y ≠ 0) : 0 < dot4 y y := by
  have := sq4_pos hy; rw [sq4_eq] at this; simp only [dot4]; nlinarith


variable {μ c : ℝ}

/-- Data from the proved geometry milestones that the argument uses. -/
structure Geo (μ c : ℝ) where
  ch : Phase → Phase
  K_smooth : ∀ s ∈ leftEnergyComponent μ c, ContDiffAt ℝ ∞ (leviCivitaHamiltonian μ c) s
  K_regular : ∀ s ∈ leftEnergyComponent μ c, fderiv ℝ (leviCivitaHamiltonian μ c) s ≠ 0
  star : ∀ s ∈ leftEnergyComponent μ c, 0 < fderiv ℝ (leviCivitaHamiltonian μ c) s s
  compact : IsCompact (leftEnergyComponent μ c)
  ch_smooth : ∀ u ∈ unitThreeSphere, ContDiffAt ℝ ∞ ch u
  ch_mem : ∀ u ∈ unitThreeSphere, ch u ∈ leftEnergyComponent μ c
  ch_ray : ∀ u ∈ unitThreeSphere, ∃ r : ℝ, 0 < r ∧ ch u = r • u
  ch_rn : ∀ y ∈ leftEnergyComponent μ c, ch (radialNormalize y) = y


lemma comp_zero {s : Phase} (hs : s ∈ leftEnergyComponent μ c) :
    leviCivitaHamiltonian μ c s = 0 :=
  (connectedComponentIn_subset _ _ hs).1

lemma comp_ne_zero (geo : Geo μ c) {s : Phase} (hs : s ∈ leftEnergyComponent μ c) : s ≠ 0 := by
  rintro rfl; have := geo.star 0 hs; simp at this

lemma K_diff (geo : Geo μ c) {s : Phase} (hs : s ∈ leftEnergyComponent μ c) :
    DifferentiableAt ℝ (leviCivitaHamiltonian μ c) s :=
  (geo.K_smooth s hs).differentiableAt (by simp)

lemma gK_ne (geo : Geo μ c) {s : Phase} (hs : s ∈ leftEnergyComponent μ c) :
    TangentialHessian.grad (leviCivitaHamiltonian μ c) s ≠ 0 := by
  intro h; apply geo.K_regular s hs
  ext w; rw [fderiv_apply_eq_dot, h]; simp [dot4]

/-- The radial retraction onto the component. -/
def Ψ (geo : Geo μ c) (y : Phase) : Phase := geo.ch (radialNormalize y)

lemma Ψ_mem (geo : Geo μ c) {y : Phase} (hy : y ≠ 0) : Ψ geo y ∈ leftEnergyComponent μ c :=
  geo.ch_mem _ (rn_mem hy)

lemma Ψ_fix (geo : Geo μ c) {p : Phase} (hp : p ∈ leftEnergyComponent μ c) : Ψ geo p = p := geo.ch_rn p hp

lemma Ψ_diff (geo : Geo μ c) {p : Phase} (hp : p ≠ 0) : DifferentiableAt ℝ (Ψ geo) p :=
  ((geo.ch_smooth _ (rn_mem hp)).differentiableAt (by simp)).comp p (rn_differentiableAt hp)

/-- The radial scalar of the retraction. -/
def ψs (geo : Geo μ c) (y : Phase) : ℝ := dot4 (Ψ geo y) y / dot4 y y

lemma Ψ_eq_smul (geo : Geo μ c) {y : Phase} (hy : y ≠ 0) : Ψ geo y = ψs geo y • y := by
  obtain ⟨r, hr, hry⟩ := geo.ch_ray _ (rn_mem hy)
  have hΨ : Ψ geo y = (r * (Real.sqrt (sq4 y))⁻¹) • y := by
    simp only [Ψ]; rw [hry, rn_eq, smul_smul]
  have hd := (dot4_self_pos hy).ne'
  rw [ψs, hΨ, dot4_smul_left, mul_div_assoc, div_self hd, mul_one]

lemma ψs_diff (geo : Geo μ c) {p : Phase} (hp : p ≠ 0) : DifferentiableAt ℝ (ψs geo) p := by
  have h1 : DifferentiableAt ℝ (fun y => dot4 (Ψ geo y) y) p := by
    have hΨ := Ψ_diff geo hp
    have : (fun y => dot4 (Ψ geo y) y) = fun y => Ψ geo y 0 * y 0 + Ψ geo y 1 * y 1 +
        Ψ geo y 2 * y 2 + Ψ geo y 3 * y 3 := rfl
    rw [this]
    have hc : ∀ i : Fin 4, DifferentiableAt ℝ (fun y => Ψ geo y i) p := fun i =>
      differentiableAt_pi.1 hΨ i
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
    fun_prop
  have h2 : DifferentiableAt ℝ (fun y : Phase => dot4 y y) p := by unfold dot4; fun_prop
  have : ψs geo = fun y => dot4 (Ψ geo y) y * (dot4 y y)⁻¹ := by
    funext y; simp [ψs, div_eq_mul_inv]
  rw [this]
  exact h1.mul (h2.inv (dot4_self_pos hp).ne')

lemma ψs_fix (geo : Geo μ c) {p : Phase} (hp : p ∈ leftEnergyComponent μ c) : ψs geo p = 1 := by
  rw [ψs, Ψ_fix geo hp, div_self (dot4_self_pos (comp_ne_zero geo hp)).ne']

lemma fderiv_Ψ (geo : Geo μ c) {p : Phase} (hp : p ∈ leftEnergyComponent μ c) (w : Phase) :
    fderiv ℝ (Ψ geo) p w = fderiv ℝ (ψs geo) p w • p + w := by
  have hp0 := comp_ne_zero geo hp
  have hn : ∀ᶠ y in 𝓝 p, y ≠ 0 := isOpen_ne.mem_nhds hp0
  have hev : Ψ geo =ᶠ[𝓝 p] fun y => ψs geo y • y :=
    hn.mono fun y hy => Ψ_eq_smul geo hy
  rw [hev.fderiv_eq]
  have h : HasFDerivAt (fun y => ψs geo y • y)
      (ψs geo p • ContinuousLinearMap.id ℝ Phase + (fderiv ℝ (ψs geo) p).smulRight p) p :=
    (ψs_diff geo hp0).hasFDerivAt.smul (hasFDerivAt_id p)
  rw [h.fderiv]
  simp [ψs_fix geo hp, add_comm]

/-- Derivatives of functions vanishing on the component vanish along its tangent space. -/
theorem tangent_deriv_zero (geo : Geo μ c) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Phase → F}
    {p : Phase} (hp : p ∈ leftEnergyComponent μ c) (hf0 : ∀ y ∈ leftEnergyComponent μ c, f y = 0)
    (hfd : DifferentiableAt ℝ f p) {w : Phase}
    (hw : fderiv ℝ (leviCivitaHamiltonian μ c) p w = 0) : fderiv ℝ f p w = 0 := by
  have hp0 := comp_ne_zero geo hp
  have hnhds : ∀ᶠ y in 𝓝 p, y ≠ 0 := isOpen_ne.mem_nhds hp0
  have hΨd := (Ψ_diff geo hp0).hasFDerivAt
  have hKd : HasFDerivAt (leviCivitaHamiltonian μ c)
      (fderiv ℝ (leviCivitaHamiltonian μ c) p) (Ψ geo p) := by
    rw [Ψ_fix geo hp]; exact (K_diff geo hp).hasFDerivAt
  -- `Ψ` fixes tangent vectors
  have hΨw : fderiv ℝ (Ψ geo) p w = w := by
    have hK0 : (leviCivitaHamiltonian μ c ∘ Ψ geo) =ᶠ[𝓝 p] fun _ => (0 : ℝ) :=
      hnhds.mono fun y hy => comp_zero (Ψ_mem geo hy)
    have hz : HasFDerivAt (leviCivitaHamiltonian μ c ∘ Ψ geo) (0 : Phase →L[ℝ] ℝ) p :=
      (hasFDerivAt_const (0:ℝ) p).congr_of_eventuallyEq hK0
    have h := congrArg (fun L => L w) ((hKd.comp p hΨd).unique hz)
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.zero_apply] at h
    rw [fderiv_Ψ geo hp, map_add, map_smul, hw, add_zero, smul_eq_mul] at h
    have hs : fderiv ℝ (ψs geo) p w = 0 :=
      (mul_eq_zero.1 h).resolve_right (geo.star p hp).ne'
    rw [fderiv_Ψ geo hp, hs, zero_smul, zero_add]
  have hfd' : HasFDerivAt f (fderiv ℝ f p) (Ψ geo p) := by rw [Ψ_fix geo hp]; exact hfd.hasFDerivAt
  have hf0' : (f ∘ Ψ geo) =ᶠ[𝓝 p] fun _ => (0 : F) :=
    hnhds.mono fun y hy => hf0 _ (Ψ_mem geo hy)
  have hz : HasFDerivAt (f ∘ Ψ geo) (0 : Phase →L[ℝ] F) p :=
    (hasFDerivAt_const (0:F) p).congr_of_eventuallyEq hf0'
  have h := congrArg (fun L => L w) ((hfd'.comp p hΨd).unique hz)
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.zero_apply] at h
  rwa [hΨw] at h

end Component

end

end RegPull

-- ===== part B2 =====

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff

namespace RegPull

noncomputable section

section Model

variable {μ c : ℝ} (M : RegularizationModel μ c)

abbrev gK (μ c : ℝ) (p : Phase) : Phase := TangentialHessian.grad (leviCivitaHamiltonian μ c) p
abbrev gG (p : Phase) : Phase := TangentialHessian.grad M.modelHamiltonian p

lemma Φ_mem_source {p : Phase} (hp : p ∈ leftEnergyComponent μ c) : p ∈ M.source :=
  M.contains_component hp

lemma Φ_mem_target {p : Phase} (hp : p ∈ leftEnergyComponent μ c) : M.toModel p ∈ M.target :=
  M.toModel_mapsTo (M.contains_component hp)

lemma Φ_smooth {p : Phase} (hp : p ∈ M.source) : ContDiffAt ℝ ∞ M.toModel p :=
  M.toModel_smooth.contDiffAt (M.source_open.mem_nhds hp)

lemma G_smooth {q : Phase} (hq : q ∈ M.target) : ContDiffAt ℝ ∞ M.modelHamiltonian q :=
  M.model_smooth.contDiffAt (M.target_open.mem_nhds hq)

lemma Φ_diff {p : Phase} (hp : p ∈ M.source) : DifferentiableAt ℝ M.toModel p :=
  (Φ_smooth M hp).differentiableAt (by simp)

lemma G_diff {q : Phase} (hq : q ∈ M.target) : DifferentiableAt ℝ M.modelHamiltonian q :=
  (G_smooth M hq).differentiableAt (by simp)

lemma gG_ne {p : Phase} (hp : p ∈ leftEnergyComponent μ c) : gG M (M.toModel p) ≠ 0 := by
  intro h; apply M.model_regular p hp
  ext w; rw [fderiv_apply_eq_dot]; change dot4 (gG M (M.toModel p)) w = 0; rw [h]; simp [dot4]

lemma dK_eq (p w : Phase) :
    fderiv ℝ (leviCivitaHamiltonian μ c) p w = dot4 w (gK μ c p) := by
  rw [fderiv_apply_eq_dot, dot4_comm]

lemma dG_eq (q w : Phase) : fderiv ℝ M.modelHamiltonian q w = dot4 w (gG M q) := by
  rw [fderiv_apply_eq_dot, dot4_comm]

/-- The coordinate change maps tangent vectors of the component to tangent vectors of the model
level. -/
lemma DΦ_tangent (geo : Geo μ c) {p : Phase} (hp : p ∈ leftEnergyComponent μ c) {w : Phase}
    (hw : dot4 w (gK μ c p) = 0) :
    dot4 (fderiv ℝ M.toModel p w) (gG M (M.toModel p)) = 0 := by
  have hpS := Φ_mem_source M hp
  have hd : DifferentiableAt ℝ (M.modelHamiltonian ∘ M.toModel) p :=
    (G_diff M (Φ_mem_target M hp)).comp p (Φ_diff M hpS)
  have h := tangent_deriv_zero geo hp (f := M.modelHamiltonian ∘ M.toModel)
    (fun y hy => M.model_zero y hy) hd (by rw [dK_eq]; exact hw)
  rw [fderiv_comp p (G_diff M (Φ_mem_target M hp)) (Φ_diff M hpS)] at h
  simpa [dG_eq] using h

lemma DΦ_XK {p : Phase} (hp : p ∈ leftEnergyComponent μ c) :
    fderiv ℝ M.toModel p (vI (gK μ c p)) = M.timeScale p • vI (gG M (M.toModel p)) := by
  have := M.vectorField p hp
  rwa [hvf_eq, hvf_eq] at this

/-- The frame-change matrix at a point of the component. -/
def Nmat (p : Phase) (c' : Plane) : Plane :=
  fc (gG M (M.toModel p)) (fderiv ℝ M.toModel p (sec (gK μ c p) c'))

lemma N_tangent (geo : Geo μ c) {p : Phase} (hp : p ∈ leftEnergyComponent μ c) {w : Phase}
    (hw : dot4 w (gK μ c p) = 0) :
    fc (gG M (M.toModel p)) (fderiv ℝ M.toModel p w) = Nmat M p (fc (gK μ c p) w) := by
  have hsplit := tangent_split (gK_ne geo hp) hw
  conv_lhs => rw [hsplit]
  rw [map_add, map_smul, DΦ_XK M hp, fc_add, smul_smul, fc_smul_vI, zero_add]
  rfl

lemma sec_lin (g : Phase) (c' : Plane) : sec g c' = c' 0 • sec g e0 + c' 1 • sec g e1 := by
  ext i; simp only [sec, e0, e1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp; ring

lemma N_lin (p : Phase) (c' : Plane) : Nmat M p c' = lin2 (Nmat M p e0) (Nmat M p e1) c' := by
  simp only [Nmat, lin2]
  rw [sec_lin, map_add, map_smul, map_smul, fc_add, fc_smul, fc_smul]

lemma N_det (geo : Geo μ c) {p : Phase} (hp : p ∈ leftEnergyComponent μ c) :
    0 < det2 (Nmat M p e0) (Nmat M p e1) := by
  have hg := gK_ne geo hp
  have hg' := gG_ne M hp
  set w0 := sec (gK μ c p) e0
  set w1 := sec (gK μ c p) e1
  have t0 : dot4 w0 (gK μ c p) = 0 := dot4_sec _ _
  have t1 : dot4 w1 (gK μ c p) = 0 := dot4_sec _ _
  have hK := omega_tangent (gK μ c p) w0 w1 t0 t1
  rw [fc_sec hg, fc_sec hg] at hK
  simp [e0, e1] at hK
  have hG := omega_tangent (gG M (M.toModel p)) _ _ (DΦ_tangent M geo hp t0)
    (DΦ_tangent M geo hp t1)
  rw [M.symplectic p (Φ_mem_source M hp)] at hG
  have hnK := nsq_pos hg
  have hnG := nsq_pos hg'
  have hdet : det2 (Nmat M p e0) (Nmat M p e1) =
      -(nsq (gG M (M.toModel p)) * (M.symplecticScale * phaseSymplecticForm w0 w1)) := by
    rw [hG]; simp [det2, Nmat, w0, w1]
  rw [hdet]
  have hω : phaseSymplecticForm w0 w1 = -(nsq (gK μ c p))⁻¹ := by
    field_simp; linarith
  rw [hω]
  have := M.symplecticScale_pos
  have : 0 < (nsq (gK μ c p))⁻¹ := inv_pos.2 hnK
  nlinarith [mul_pos hnG (mul_pos M.symplecticScale_pos this)]

lemma N_inj (geo : Geo μ c) {p : Phase} (hp : p ∈ leftEnergyComponent μ c) {c' : Plane}
    (h : Nmat M p c' = 0) : c' = 0 := by
  rw [N_lin] at h
  exact lin2_eq_zero (N_det M geo hp).ne' h

lemma fderiv_contAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Phase → F}
    {p : Phase} (hf : ContDiffAt ℝ ∞ f p) : ContinuousAt (fderiv ℝ f) p :=
  (hf.fderiv_right (m := 0) (by simp)).continuousAt

lemma grad_contAt {f : Phase → ℝ} {p : Phase} (hf : ContDiffAt ℝ ∞ f p) :
    ContinuousAt (TangentialHessian.grad f) p := by
  have h := fderiv_contAt hf
  exact continuousAt_pi.2 fun i => h.clm_apply continuousAt_const

lemma fc_cont : Continuous fun q : Phase × Phase => fc q.1 q.2 := by
  unfold fc dot4 vJ vK
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

lemma sec_contAt {g : Phase} (hg : g ≠ 0) (c' : Plane) : ContinuousAt (fun g => sec g c') g := by
  unfold sec
  have hn : ContinuousAt nsq g := by unfold nsq dot4; fun_prop
  have : ContinuousAt (fun g => (nsq g)⁻¹) g := hn.inv₀ (nsq_pos hg).ne'
  refine this.smul ?_
  unfold vJ vK; fun_prop

lemma N_contAt (geo : Geo μ c) {p : Phase} (hp : p ∈ leftEnergyComponent μ c) (c' : Plane) :
    ContinuousAt (fun p => Nmat M p c') p := by
  have hpS := Φ_mem_source M hp
  have h1 : ContinuousAt (fun p => gG M (M.toModel p)) p :=
    (grad_contAt (G_smooth M (Φ_mem_target M hp))).comp (Φ_diff M hpS).continuousAt
  have h2 : ContinuousAt (fun p => fderiv ℝ M.toModel p) p := fderiv_contAt (Φ_smooth M hpS)
  have h3 : ContinuousAt (fun p => sec (gK μ c p) c') p :=
    (sec_contAt (gK_ne geo hp) c').comp (grad_contAt (geo.K_smooth p hp))
  have h4 : ContinuousAt (fun p => fderiv ℝ M.toModel p (sec (gK μ c p) c')) p :=
    h2.clm_apply h3
  exact fc_cont.continuousAt.comp (f := fun p => (gG M (M.toModel p), _)) (h1.prodMk h4)

end Model

end

end RegPull

-- ===== part D =====

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff

namespace RegPull

noncomputable section

/-! ## Part D: the linearized flows along the orbit -/

lemma natle (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by
  exact_mod_cast (WithTop.coe_le_coe.2 (le_top : (n : ℕ∞) ≤ ⊤))

lemma one_add_one_le : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by
  have := natle 2; norm_num at this ⊢; exact this

lemma hvf_eq_fun (F : Phase → ℝ) :
    hamiltonianVectorField F = fun p => ![fderiv ℝ F p (coordinateVector 2),
      fderiv ℝ F p (coordinateVector 3), -fderiv ℝ F p (coordinateVector 0),
      -fderiv ℝ F p (coordinateVector 1)] := rfl

lemma hvf_smooth {F : Phase → ℝ} {p : Phase} (hF : ContDiffAt ℝ ∞ F p) :
    ContDiffAt ℝ ∞ (hamiltonianVectorField F) p := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ F) p := hF.fderiv_right (by simp)
  have h : ∀ i : Fin 4, ContDiffAt ℝ ∞ (fun p => fderiv ℝ F p (coordinateVector i)) p :=
    fun i => hd.clm_apply contDiffAt_const
  rw [hvf_eq_fun]
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · simpa using h 2
  · simpa using h 3
  · simpa using (h 0).neg
  · simpa using (h 1).neg

lemma vI_ne {g : Phase} (hg : g ≠ 0) : vI g ≠ 0 := by
  intro h; apply hg
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [vI] at h0 h1 h2 h3
  ext i; fin_cases i <;> simp [*]

lemma dF_hvf (F : Phase → ℝ) (p : Phase) : fderiv ℝ F p (hamiltonianVectorField F p) = 0 := by
  rw [hvf_eq, fderiv_apply_eq_dot]; simp [dot4, vI]; ring

section Orbit

variable {μ c : ℝ}

/-- The tangent condition `dK(x t) (Y t v) = 0` propagates along the linearized flow. -/
lemma conserve (geo : Geo μ c) {x : ℝ → Phase} (hxS : ∀ t, x t ∈ leftEnergyComponent μ c)
    (hder : ∀ t, HasDerivAt x (hamiltonianVectorField (leviCivitaHamiltonian μ c) (x t)) t)
    {Y : ℝ → (Phase →L[ℝ] Phase)} (hY0 : Y 0 = ContinuousLinearMap.id ℝ Phase)
    (hY : ∀ t, HasDerivAt Y
      ((fderiv ℝ (hamiltonianVectorField (leviCivitaHamiltonian μ c)) (x t)).comp (Y t)) t)
    {v : Phase} (hv : fderiv ℝ (leviCivitaHamiltonian μ c) (x 0) v = 0) :
    ∀ t, fderiv ℝ (leviCivitaHamiltonian μ c) (x t) (Y t v) = 0 := by
  set K := leviCivitaHamiltonian μ c
  set XK := hamiltonianVectorField K
  -- derivative of the conserved quantity
  have hderiv : ∀ t, HasDerivAt (fun t => fderiv ℝ K (x t) (Y t v)) 0 t := by
    intro t
    have hp := hxS t
    have hKs := geo.K_smooth _ hp
    have hdK : HasFDerivAt (fderiv ℝ K) (fderiv ℝ (fderiv ℝ K) (x t)) (x t) :=
      ((hKs.fderiv_right (m := 1) one_add_one_le).differentiableAt (by simp)).hasFDerivAt
    have hc : HasDerivAt (fun t => fderiv ℝ K (x t)) (fderiv ℝ (fderiv ℝ K) (x t) (XK (x t))) t :=
      hdK.comp_hasDerivAt t (hder t)
    have hu : HasDerivAt (fun t => Y t v)
        ((fderiv ℝ XK (x t)).comp (Y t) v) t := by
      have := (hY t)
      exact this.clm_apply (hasDerivAt_const t v) |>.congr_deriv (by rw [map_zero, add_zero])
    have hcu := hc.clm_apply hu
    refine hcu.congr_deriv ?_
    -- the identity `dK(X_K) = 0` differentiated in direction `Y t v`
    have hXd : HasFDerivAt XK (fderiv ℝ XK (x t)) (x t) :=
      ((hvf_smooth hKs).differentiableAt (by simp)).hasFDerivAt
    have hzero : HasFDerivAt (fun p => fderiv ℝ K p (XK p))
        ((fderiv ℝ K (x t)).comp (fderiv ℝ XK (x t)) +
          (fderiv ℝ (fderiv ℝ K) (x t)).flip (XK (x t))) (x t) := hdK.clm_apply hXd
    have hzero' : HasFDerivAt (fun p => fderiv ℝ K p (XK p)) (0 : Phase →L[ℝ] ℝ) (x t) := by
      have : (fun p => fderiv ℝ K p (XK p)) = fun _ => (0:ℝ) := funext fun p => dF_hvf K p
      rw [this]; exact hasFDerivAt_const 0 _
    have h := congrArg (fun L => L (Y t v)) (hzero.unique hzero')
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply] at h
    have hsym := (hKs.isSymmSndFDerivAt (by simp; exact ENat.LEInfty.out)) (XK (x t)) (Y t v)
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [hsym]; linarith
  intro t
  have hdiff : Differentiable ℝ (fun t => fderiv ℝ K (x t) (Y t v)) :=
    fun t => (hderiv t).differentiableAt
  have := is_const_of_deriv_eq_zero hdiff (fun t => (hderiv t).deriv) t 0
  rw [this, hY0]; exact hv

end Orbit

end

end RegPull

-- ===== part D2 =====

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff

namespace RegPull

noncomputable section

section Transport

variable {μ c : ℝ} (M : RegularizationModel μ c)

abbrev XK (μ c : ℝ) : Phase → Phase := hamiltonianVectorField (leviCivitaHamiltonian μ c)
abbrev XG : Phase → Phase := hamiltonianVectorField M.modelHamiltonian

/-- The smooth extension of the time scale off the component. -/
def lt (μ c : ℝ) (M : RegularizationModel μ c) (p : Phase) : ℝ :=
  dot4 (fderiv ℝ M.toModel p (XK μ c p)) (XG M (M.toModel p)) /
    dot4 (XG M (M.toModel p)) (XG M (M.toModel p))

lemma XG_ne {p : Phase} (hp : p ∈ leftEnergyComponent μ c) : XG M (M.toModel p) ≠ 0 := by
  simp only [XG]; rw [hvf_eq]; exact vI_ne (gG_ne M hp)

lemma DΦ_XK' {p : Phase} (hp : p ∈ leftEnergyComponent μ c) :
    fderiv ℝ M.toModel p (XK μ c p) = M.timeScale p • XG M (M.toModel p) := M.vectorField p hp

lemma lt_eq {p : Phase} (hp : p ∈ leftEnergyComponent μ c) : lt μ c M p = M.timeScale p := by
  have h := (dot4_self_pos (XG_ne M hp)).ne'
  rw [lt, DΦ_XK' M hp, dot4_smul_left, mul_div_assoc, div_self h, mul_one]

lemma dot4_contDiffAt {f g : Phase → Phase} {p : Phase} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f p) (hg : ContDiffAt ℝ n g p) :
    ContDiffAt ℝ n (fun p => dot4 (f p) (g p)) p := by
  have hf' : ∀ i, ContDiffAt ℝ n (fun p => f p i) p := fun i => contDiffAt_pi.1 hf i
  have hg' : ∀ i, ContDiffAt ℝ n (fun p => g p i) p := fun i => contDiffAt_pi.1 hg i
  unfold dot4
  exact ((((hf' 0).mul (hg' 0)).add ((hf' 1).mul (hg' 1))).add ((hf' 2).mul (hg' 2))).add
    ((hf' 3).mul (hg' 3))

lemma two_le_inf : (2 : WithTop ℕ∞) ≤ ∞ := natle 2

lemma DΦ_smooth2 {p : Phase} (hp : p ∈ M.source) :
    ContDiffAt ℝ 2 (fun p => fderiv ℝ M.toModel p) p :=
  (Φ_smooth M hp).fderiv_right (by have := natle 3; norm_num at this ⊢; exact this)

lemma XGΦ_smooth {p : Phase} (hp : p ∈ leftEnergyComponent μ c) :
    ContDiffAt ℝ 2 (fun p => XG M (M.toModel p)) p :=
  ((hvf_smooth (G_smooth M (Φ_mem_target M hp))).of_le two_le_inf).comp p
    ((Φ_smooth M (Φ_mem_source M hp)).of_le two_le_inf)

lemma XK_smooth (geo : Geo μ c) {p : Phase} (hp : p ∈ leftEnergyComponent μ c) :
    ContDiffAt ℝ ∞ (XK μ c) p := hvf_smooth (geo.K_smooth p hp)

lemma DΦXK_smooth (geo : Geo μ c) {p : Phase} (hp : p ∈ leftEnergyComponent μ c) :
    ContDiffAt ℝ 2 (fun p => fderiv ℝ M.toModel p (XK μ c p)) p :=
  (DΦ_smooth2 M (Φ_mem_source M hp)).clm_apply ((XK_smooth geo hp).of_le two_le_inf)

lemma lt_smooth (geo : Geo μ c) {p : Phase} (hp : p ∈ leftEnergyComponent μ c) :
    ContDiffAt ℝ 2 (lt μ c M) p := by
  unfold lt
  exact (dot4_contDiffAt (DΦXK_smooth M geo hp) (XGΦ_smooth M hp)).div
    (dot4_contDiffAt (XGΦ_smooth M hp) (XGΦ_smooth M hp)) (dot4_self_pos (XG_ne M hp)).ne'

lemma tangent_hasFDeriv_zero (geo : Geo μ c) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Phase → F} {f' : Phase →L[ℝ] F} {p : Phase}
    (hp : p ∈ leftEnergyComponent μ c) (hf0 : ∀ y ∈ leftEnergyComponent μ c, f y = 0)
    (hf : HasFDerivAt f f' p) {w : Phase}
    (hw : fderiv ℝ (leviCivitaHamiltonian μ c) p w = 0) : f' w = 0 := by
  rw [← hf.fderiv]; exact tangent_deriv_zero geo hp hf0 hf.differentiableAt hw

/-- The transport identity for the pushed-forward linearized vector. -/
lemma U_deriv (geo : Geo μ c) {x : ℝ → Phase} (hxS : ∀ t, x t ∈ leftEnergyComponent μ c)
    (hder : ∀ t, HasDerivAt x (XK μ c (x t)) t)
    {Y : ℝ → (Phase →L[ℝ] Phase)}
    (hY : ∀ t, HasDerivAt Y ((fderiv ℝ (XK μ c) (x t)).comp (Y t)) t)
    {v : Phase} (hcons : ∀ t, fderiv ℝ (leviCivitaHamiltonian μ c) (x t) (Y t v) = 0) (t : ℝ) :
    HasDerivAt (fun t => fderiv ℝ M.toModel (x t) (Y t v))
      (M.timeScale (x t) • fderiv ℝ (XG M) (M.toModel (x t)) (fderiv ℝ M.toModel (x t) (Y t v)) +
        fderiv ℝ (lt μ c M) (x t) (Y t v) • XG M (M.toModel (x t))) t := by
  set p := x t
  have hp := hxS t
  have hpS := Φ_mem_source M hp
  have h1 : HasFDerivAt (fun p => fderiv ℝ M.toModel p) (fderiv ℝ (fderiv ℝ M.toModel) p) p :=
    ((DΦ_smooth2 M hpS).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (XK μ c) (fderiv ℝ (XK μ c) p) p :=
    ((XK_smooth geo hp).differentiableAt (by simp)).hasFDerivAt
  have hΦd : HasFDerivAt M.toModel (fderiv ℝ M.toModel p) p := (Φ_diff M hpS).hasFDerivAt
  have hXGd : HasFDerivAt (XG M) (fderiv ℝ (XG M) (M.toModel p)) (M.toModel p) :=
    (((hvf_smooth (G_smooth M (Φ_mem_target M hp))).differentiableAt (by simp))).hasFDerivAt
  have h3 : HasFDerivAt (lt μ c M) (fderiv ℝ (lt μ c M) p) p :=
    ((lt_smooth M geo hp).differentiableAt (by simp)).hasFDerivAt
  have h4 : HasFDerivAt (fun p => XG M (M.toModel p))
      ((fderiv ℝ (XG M) (M.toModel p)).comp (fderiv ℝ M.toModel p)) p := hXGd.comp p hΦd
  have hA := h1.clm_apply h2
  have hB := h3.smul h4
  have hE := hA.sub hB
  have hz := tangent_hasFDeriv_zero geo hp (fun y hy => by
      show fderiv ℝ M.toModel y (XK μ c y) - lt μ c M y • XG M (M.toModel y) = 0
      rw [lt_eq M hy, DΦ_XK' M hy, sub_self]) hE (hcons t)
  have hc : HasDerivAt (fun t => fderiv ℝ M.toModel (x t))
      (fderiv ℝ (fderiv ℝ M.toModel) p (XK μ c p)) t := h1.comp_hasDerivAt t (hder t)
  have hu : HasDerivAt (fun t => Y t v) ((fderiv ℝ (XK μ c) p) (Y t v)) t :=
    ((hY t).clm_apply (hasDerivAt_const t v)).congr_deriv (by
      rw [map_zero, add_zero]; rfl)
  refine (hc.clm_apply hu).congr_deriv ?_
  have hsym : ((fderiv ℝ (fderiv ℝ M.toModel) p) (XK μ c p)) (Y t v) =
      ((fderiv ℝ (fderiv ℝ M.toModel) p) (Y t v)) (XK μ c p) :=
    ((Φ_smooth M hpS).isSymmSndFDerivAt (by simp; exact ENat.LEInfty.out)) (XK μ c p) (Y t v)
  have hlt : lt μ c M p = M.timeScale p := lt_eq M hp
  simp at hz
  rw [hlt, sub_eq_zero] at hz
  show ((fderiv ℝ (fderiv ℝ M.toModel) p) (XK μ c p)) (Y t v) +
      (fderiv ℝ M.toModel p) ((fderiv ℝ (XK μ c) p) (Y t v)) = _
  rw [hsym, add_comm, hz]

end Transport

end

end RegPull

-- ===== part G =====

open BirkhoffGlobalSection Set Filter Topology Complex
open scoped ContDiff

namespace RegPull

noncomputable section

lemma fderiv_contAt2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Phase → F}
    {p : Phase} (hf : ContDiffAt ℝ 2 f p) : ContinuousAt (fderiv ℝ f) p :=
  (hf.fderiv_right (m := 0) (by norm_num)).continuousAt

theorem main (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c)
    (M : RegularizationModel μ c) (S : Set Phase)
    (hS : IsDynamicallyConvexOn M.modelHamiltonian S) :
    IsDynamicallyConvexOn (leviCivitaHamiltonian μ c)
      (leftEnergyComponent μ c ∩ M.toModel ⁻¹' S) := by
  -- geometry of the component
  obtain ⟨hcomp, hKreg, -, -, -⟩ := left_energy_component_geometry μ c hμ0 hμ1 hc
  obtain ⟨ch, hch1, hch2⟩ := left_energy_component_smooth_radial_chart μ c hμ0 hμ1 hc
  have hstar := left_energy_component_radial_derivative_pos μ c hμ0 hμ1 hc
  let geo : Geo μ c :=
    { ch := ch, K_smooth := fun s hs => (hKreg s hs).1, K_regular := fun s hs => (hKreg s hs).2,
      star := hstar, compact := hcomp, ch_smooth := fun u hu => (hch1 u hu).1,
      ch_mem := fun u hu => (hch1 u hu).2.1, ch_ray := fun u hu => (hch1 u hu).2.2.2.2,
      ch_rn := hch2 }
  -- the closed orbit and its linearization
  intro x T hx
  obtain ⟨hT, hmem, hder, hper⟩ := hx
  intro Y hY0 hY v hv hfcv θ hθc hpol
  have hxS : ∀ t, x t ∈ leftEnergyComponent μ c := fun t => (hmem t).1
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hder t).continuousAt
  have hYc : Continuous Y := continuous_iff_continuousAt.2 fun t => (hY t).continuousAt
  have hcons := conserve geo hxS hder hY0 hY hv
  have hcons' : ∀ t, dot4 (Y t v) (gK μ c (x t)) = 0 := fun t => by
    rw [← dK_eq]; exact hcons t
  set a : ℝ → Plane := fun t => fc (gK μ c (x t)) (Y t v) with ha_def
  have hpol' : ∀ t, ∃ ρ : ℝ, 0 < ρ ∧ a t = ![ρ * Real.cos (θ t), ρ * Real.sin (θ t)] := by
    intro t; obtain ⟨ρ, hρ, h⟩ := hpol t; exact ⟨ρ, hρ, by rw [← h, tfc_eq]⟩
  have ha0 : ∀ t, a t ≠ 0 := by
    intro t h
    obtain ⟨ρ, hρ, h'⟩ := hpol' t
    rw [h] at h'
    have h0 := congrFun h' 0; have h1 := congrFun h' 1
    simp at h0 h1
    have := Real.sin_sq_add_cos_sq (θ t)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> first | linarith | nlinarith
  have hac : Continuous a := by
    have h1 : Continuous fun t => gK μ c (x t) := continuous_iff_continuousAt.2 fun t =>
      (grad_contAt (geo.K_smooth _ (hxS t))).comp hxc.continuousAt
    have h2 : Continuous fun t => Y t v := hYc.clm_apply continuous_const
    exact fc_cont.comp (h1.prodMk h2)
  ------------------------------------------------------------------
  -- time change
  set lam : ℝ → ℝ := fun t => M.timeScale (x t) with hlam_def
  have hlamc : Continuous lam :=
    M.timeScale_continuous.comp_continuous hxc fun t => Φ_mem_source M (hxS t)
  obtain ⟨p0, hp0, hmin⟩ := hcomp.exists_isMinOn ⟨x 0, hxS 0⟩
    (M.timeScale_continuous.mono fun p hp => M.contains_component hp)
  set m := M.timeScale p0
  have hm : 0 < m := M.timeScale_pos p0 hp0
  have hlam_ge : ∀ t, m ≤ lam t := fun t => hmin (hxS t)
  have hlam_pos : ∀ t, 0 < lam t := fun t => hm.trans_le (hlam_ge t)
  set σ : ℝ → ℝ := fun t => ∫ u in (0:ℝ)..t, lam u with hσ_def
  have hσd : ∀ t, HasDerivAt σ (lam t) t := fun t =>
    (hlamc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hσc : Continuous σ := continuous_iff_continuousAt.2 fun t => (hσd t).continuousAt
  have hσmono : StrictMono σ :=
    strictMono_of_deriv_pos fun t => by rw [(hσd t).deriv]; exact hlam_pos t
  have hσ0 : σ 0 = 0 := by simp [σ]
  have hmd : ∀ t, HasDerivAt (fun t => σ t - m * t) (lam t - m * 1) t := fun t =>
    (hσd t).sub ((hasDerivAt_id t).const_mul m)
  have hmon : Monotone fun t => σ t - m * t := by
    apply monotone_of_deriv_nonneg
    · exact fun t => (hmd t).differentiableAt
    · intro t
      rw [(hmd t).deriv]
      linarith [hlam_ge t]
  have hlow : ∀ t, 0 ≤ t → m * t ≤ σ t := fun t ht => by
    have := hmon ht; simp [hσ0] at this; linarith
  have hup : ∀ t, t ≤ 0 → σ t ≤ m * t := fun t ht => by
    have := hmon ht; simp [hσ0] at this; linarith
  have hsurj : Function.Surjective σ := by
    refine hσc.surjective ?_ ?_
    · refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hm)
      filter_upwards [eventually_ge_atTop 0] with t ht using hlow t ht
    · refine tendsto_atBot_mono' atBot ?_ (tendsto_id.const_mul_atBot hm)
      filter_upwards [eventually_le_atBot 0] with t ht using hup t ht
  set e := StrictMono.orderIsoOfSurjective σ hσmono hsurj
  set τ : ℝ → ℝ := ⇑e.symm
  have hστ : ∀ s, σ (τ s) = s := fun s => e.apply_symm_apply s
  have hτσ : ∀ t, τ (σ t) = t := fun t => e.symm_apply_apply t
  have hτc : Continuous τ := e.symm.continuous
  have hτ0 : τ 0 = 0 := by have := hτσ 0; rwa [hσ0] at this
  have hτd : ∀ s, HasDerivAt τ (lam (τ s))⁻¹ s := fun s =>
    HasDerivAt.of_local_left_inverse hτc.continuousAt (hσd (τ s)) (hlam_pos _).ne'
      (Eventually.of_forall hστ)
  -- the transported orbit
  set z : ℝ → Phase := fun s => M.toModel (x (τ s)) with hz_def
  have hzT : ∀ s, z s ∈ M.target := fun s => Φ_mem_target M (hxS _)
  have hzd : ∀ s, HasDerivAt z (XG M (z s)) s := by
    intro s
    have hxτ : HasDerivAt (fun s => x (τ s)) ((lam (τ s))⁻¹ • XK μ c (x (τ s))) s :=
      (hder (τ s)).scomp s (hτd s)
    have := (Φ_diff M (Φ_mem_source M (hxS (τ s)))).hasFDerivAt.comp_hasDerivAt s hxτ
    refine this.congr_deriv ?_
    rw [map_smul, DΦ_XK' M (hxS _), smul_smul, inv_mul_cancel₀ (hlam_pos _).ne', one_smul]
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun s => (hzd s).continuousAt
  set T' := σ T
  have hT' : 0 < T' := by rw [← hσ0]; exact hσmono hT
  have hz0 : z 0 = M.toModel (x 0) := by simp [z, hτ0]
  have hzsol : IsPeriodicHamiltonianSolutionIn M.modelHamiltonian S z T' := by
    refine ⟨hT', fun s => (hmem (τ s)).2, hzd, ?_⟩
    simp only [z, T', hτσ, hτ0, hper]
  ------------------------------------------------------------------
  -- the model linearized flow
  set A : ℝ → (Phase →L[ℝ] Phase) := fun s => fderiv ℝ (XG M) (z s)
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun s =>
    (fderiv_contAt (hvf_smooth (G_smooth M (hzT s)))).comp hzc.continuousAt
  obtain ⟨YG, hYG0, hYGd⟩ := linear_ode_exists hAc
  set v' := fderiv ℝ M.toModel (x 0) v
  have hv' : fderiv ℝ M.modelHamiltonian (z 0) v' = 0 := by
    rw [hz0, dG_eq]
    have := DΦ_tangent M geo (hxS 0) (w := v) (by have := hcons' 0; rwa [hY0] at this)
    exact this
  -- transport relation
  set U : ℝ → Phase := fun t => fderiv ℝ M.toModel (x t) (Y t v)
  have hUd := U_deriv M geo hxS hder hY hcons
  set β : ℝ → ℝ := fun t => fderiv ℝ (lt μ c M) (x t) (Y t v)
  have hβc : Continuous β := continuous_iff_continuousAt.2 fun t =>
    ((fderiv_contAt2 (lt_smooth M geo (hxS t))).comp hxc.continuousAt).clm_apply
      (hYc.clm_apply continuous_const).continuousAt
  set g : ℝ → ℝ := fun s => β (τ s) / lam (τ s)
  have hgc : Continuous g := (hβc.comp hτc).div (hlamc.comp hτc) fun s => (hlam_pos _).ne'
  set cc : ℝ → ℝ := fun s => ∫ u in (0:ℝ)..s, g u
  have hccd : ∀ s, HasDerivAt cc (g s) s := fun s => (hgc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hXGz : ∀ s, HasDerivAt (fun s => XG M (z s)) (A s (XG M (z s))) s := fun s =>
    ((hvf_smooth (G_smooth M (hzT s))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      s (hzd s)
  set D : ℝ → Phase := fun s => U (τ s) - YG s v' - cc s • XG M (z s)
  have hDd : ∀ s, HasDerivAt D (A s (D s)) s := by
    intro s
    have h1 : HasDerivAt (fun s => U (τ s)) ((lam (τ s))⁻¹ •
        (M.timeScale (x (τ s)) • fderiv ℝ (XG M) (M.toModel (x (τ s)))
          (fderiv ℝ M.toModel (x (τ s)) (Y (τ s) v)) +
          fderiv ℝ (lt μ c M) (x (τ s)) (Y (τ s) v) • XG M (M.toModel (x (τ s))))) s :=
      (hUd (τ s)).scomp s (hτd s)
    have h2 : HasDerivAt (fun s => YG s v') (A s (YG s v')) s :=
      ((hYGd s).clm_apply (hasDerivAt_const s v')).congr_deriv (by simp)
    have h3 := (hccd s).smul (hXGz s)
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    simp only [D, U, A, g, β, map_sub, map_smul]
    rw [smul_add, smul_smul, inv_mul_cancel₀ (hlam_pos _).ne', one_smul, smul_smul]
    simp only [z]
    rw [div_eq_inv_mul]
    abel
  have hD0 : D 0 = 0 := by
    simp only [D, U, cc, hτ0, hY0, ContinuousLinearMap.id_apply, intervalIntegral.integral_same,
      zero_smul, sub_zero, v']
    rw [hYG0]; simp
  have hDz := linear_ode_unique hAc hDd hD0
  have hYGv : ∀ s, YG s v' = U (τ s) - cc s • XG M (z s) := fun s => by
    have := hDz s; simp only [D] at this; rw [sub_sub, sub_eq_zero] at this
    rw [this]; abel
  -- frame coordinates of the model solution
  set b : ℝ → Plane := fun s => fc (gG M (z s)) (YG s v')
  have hbU : ∀ s, b s = fc (gG M (z s)) (U (τ s)) := fun s => by
    simp only [b]; rw [hYGv, sub_eq_add_neg, fc_add, ← neg_smul]
    simp only [XG]; rw [hvf_eq, fc_smul_vI, add_zero]
  have hbσ : ∀ t, b (σ t) = Nmat M (x t) (a t) := fun t => by
    rw [hbU]; simp only [z, U, hτσ]
    exact N_tangent M geo (hxS t) (hcons' t)
  have hb0 : ∀ s, b s ≠ 0 := fun s h => by
    rw [← hστ s, hbσ] at h
    exact ha0 _ (N_inj M geo (hxS _) h)
  have hbc : Continuous b := by
    have h1 : Continuous fun s => gG M (z s) := continuous_iff_continuousAt.2 fun s =>
      (grad_contAt (G_smooth M (hzT s))).comp hzc.continuousAt
    have hYGc : Continuous YG := continuous_iff_continuousAt.2 fun s => (hYGd s).continuousAt
    exact fc_cont.comp (h1.prodMk (hYGc.clm_apply continuous_const))
  obtain ⟨Lb, hLbc, hLb⟩ := exists_log_lift_real (b := fun s => toC (b s))
    (toC_continuous.comp hbc) (fun s => by rw [Ne, toC_eq_zero]; exact hb0 s)
  set θb : ℝ → ℝ := fun s => (Lb s).im
  have hwind := hS z T' hzsol YG hYG0 (fun s => (hYGd s).congr_deriv rfl) v' hv'
    (by rw [tfc_eq]; have := hb0 0; simpa [b, hYG0] using this) θb
    (Complex.continuous_im.comp hLbc) (fun s => ⟨Real.exp (Lb s).re, Real.exp_pos _, by
      rw [tfc_eq]; exact polar_of_exp (hLb s)⟩)
  ------------------------------------------------------------------
  -- the homotopies
  set uh : ℝ → Phase := fun t => radialNormalize (x t)
  have huhd : Differentiable ℝ uh := fun t =>
    (rn_differentiableAt (comp_ne_zero geo (hxS t))).comp t (hder t).differentiableAt
  have huhS : ∀ t, uh t ∈ unitThreeSphere := fun t => rn_mem (comp_ne_zero geo (hxS t))
  obtain ⟨q, hqS, hq⟩ := exists_unit_off_curve huhd
  have hnqS : -q ∈ unitThreeSphere := by
    show sq4 (-q) = 1; have h1 : sq4 q = 1 := hqS
    rw [show -q = (-1 : ℝ) • q by simp, sq4_smul, h1]; norm_num
  set u : ℝ → ℝ → Phase := fun μ' t => radialNormalize ((1 - μ') • uh t - μ' • q)
  have hune : ∀ μ' ∈ Icc (0:ℝ) 1, ∀ t, (1 - μ') • uh t - μ' • q ≠ 0 := by
    intro μ' hμ' t h
    have h' : (1 - μ') • uh t = μ' • q := sub_eq_zero.1 h
    have hsq := congrArg sq4 h'
    rw [sq4_smul, sq4_smul, show sq4 (uh t) = 1 from huhS t, show sq4 q = 1 from hqS] at hsq
    have hμh : μ' = 1 / 2 := by nlinarith [hμ'.1, hμ'.2]
    rw [hμh] at h'
    norm_num at h'
    exact hq t h'
  have humem : ∀ μ' ∈ Icc (0:ℝ) 1, ∀ t, u μ' t ∈ unitThreeSphere := fun μ' h t =>
    rn_mem (hune μ' h t)
  have hu0 : ∀ t, ch (u 0 t) = x t := fun t => by
    simp only [u, sub_zero, one_smul, zero_smul]
    rw [rn_unit (huhS t)]; exact hch2 _ (hxS t)
  have hu1 : ∀ t, u 1 t = -q := fun t => by
    simp only [u, sub_self, zero_smul, one_smul, zero_sub]; exact rn_unit hnqS
  have huper : ∀ μ', u μ' T = u μ' 0 := fun μ' => by simp only [u, uh, hper]
  set p0' := ch (-q)
  have hp0' : p0' ∈ leftEnergyComponent μ c := (hch1 _ hnqS).2.1
  have hdet0 := N_det M geo hp0'
  obtain ⟨col0, col1, hc0, hc1, hc00, hc10, hc01, hc11, hcdet⟩ :=
    exists_glpath (Nmat M p0' e0) (Nmat M p0' e1) hdet0
  have hT0 : (0:ℝ) ≤ T := hT.le
  let t0 : Icc (0:ℝ) T := ⟨0, le_rfl, hT0⟩
  let tT : Icc (0:ℝ) T := ⟨T, hT0, le_rfl⟩
  -- stage 1: from the identity to the constant frame change
  let H1 : C(unitInterval × Icc (0:ℝ) T, ℂ) :=
    ⟨fun p => toC (lin2 (col0 p.1) (col1 p.1) (a p.2)), by
      unfold lin2
      have : Continuous fun p : unitInterval × Icc (0:ℝ) T => a p.2 :=
        hac.comp (continuous_subtype_val.comp continuous_snd)
      have h0 : Continuous fun p : unitInterval × Icc (0:ℝ) T => col0 p.1 :=
        hc0.comp (continuous_subtype_val.comp continuous_fst)
      have h1 : Continuous fun p : unitInterval × Icc (0:ℝ) T => col1 p.1 :=
        hc1.comp (continuous_subtype_val.comp continuous_fst)
      exact toC_continuous.comp ((((continuous_apply 0).comp this).smul h0).add
        (((continuous_apply 1).comp this).smul h1))⟩
  have hdetI : ∀ l : unitInterval, det2 (col0 l) (col1 l) ≠ 0 := fun l =>
    (hcdet l ⟨l.2.1, l.2.2⟩).ne'
  have hH1 : ∀ p, H1 p ≠ 0 := fun p h => by
    rw [show H1 p = toC (lin2 (col0 p.1) (col1 p.1) (a p.2)) from rfl, toC_eq_zero] at h
    exact ha0 _ (lin2_eq_zero (hdetI p.1) h)
  have hαn : ∀ t, 0 < ‖toC (a t)‖ := fun t =>
    norm_pos_iff.2 (by rw [Ne, toC_eq_zero]; exact ha0 t)
  let f1 : C(Icc (0:ℝ) T, ℂ) :=
    ⟨fun t => (Real.log ‖toC (a t)‖ : ℂ) + (θ t : ℂ) * I, by
      have h1 : Continuous fun t : Icc (0:ℝ) T => Real.log ‖toC (a t)‖ :=
        (Real.continuousOn_log.comp_continuous
          ((toC_continuous.comp hac).norm.comp continuous_subtype_val)
          fun t => (hαn t).ne')
      have h2 : Continuous fun t : Icc (0:ℝ) T => θ t := hθc.comp continuous_subtype_val
      fun_prop⟩
  have hf1 : ∀ t, exp (f1 t) = H1 (0, t) := by
    intro t
    obtain ⟨ρ, hρ, hρa⟩ := hpol' t
    have hH : H1 (0, t) = toC (a t) := by
      show toC (lin2 (col0 0) (col1 0) (a t)) = _
      rw [hc00, hc10, lin2_e]
    rw [hH]
    show exp ((Real.log ‖toC (a t)‖ : ℂ) + (θ t : ℂ) * I) = _
    rw [exp_add, ← Complex.ofReal_exp, Real.exp_log (hαn t), hρa, toC_polar]
    congr 1
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hρ]
  obtain ⟨L1, hL1, hL10⟩ := exists_log_lift_homotopy H1 hH1 f1 hf1
  -- stage 2: contract the loop on the sphere
  have hNc : ∀ (cv : Plane), Continuous fun p : unitInterval × Icc (0:ℝ) T =>
      Nmat M (ch (u (1 - p.1) p.2)) cv := by
    intro cv
    refine continuous_iff_continuousAt.2 fun p => ?_
    have hl : (1 - (p.1 : ℝ)) ∈ Icc (0:ℝ) 1 := ⟨by linarith [p.1.2.2], by linarith [p.1.2.1]⟩
    have hy := hune _ hl p.2
    have hu : ContinuousAt (fun p : unitInterval × Icc (0:ℝ) T => u (1 - p.1) p.2) p := by
      have huc : Continuous uh := huhd.continuous
      refine (rn_continuousAt hy).comp (f := fun p : unitInterval × Icc (0:ℝ) T =>
        (1 - (1 - (p.1:ℝ))) • uh p.2 - (1 - (p.1:ℝ)) • q) ?_
      exact Continuous.continuousAt (by fun_prop)
    have hch : ContinuousAt ch (u (1 - p.1) p.2) :=
      ((hch1 _ (humem _ hl p.2)).1).continuousAt
    exact (N_contAt M geo ((hch1 _ (humem _ hl p.2)).2.1) cv).comp
      (f := fun p : unitInterval × Icc (0:ℝ) T => ch (u (1 - p.1) p.2))
      (hch.comp (f := fun p : unitInterval × Icc (0:ℝ) T => u (1 - p.1) p.2) hu)
  let H2 : C(unitInterval × Icc (0:ℝ) T, ℂ) :=
    ⟨fun p => toC (Nmat M (ch (u (1 - p.1) p.2)) (a p.2)), by
      have : (fun p : unitInterval × Icc (0:ℝ) T => toC (Nmat M (ch (u (1 - p.1) p.2)) (a p.2))) =
          fun p => toC (lin2 (Nmat M (ch (u (1 - p.1) p.2)) e0)
            (Nmat M (ch (u (1 - p.1) p.2)) e1) (a p.2)) := by
        funext p; rw [← N_lin]
      rw [this]
      unfold lin2
      have ha' : Continuous fun p : unitInterval × Icc (0:ℝ) T => a p.2 :=
        hac.comp (continuous_subtype_val.comp continuous_snd)
      exact toC_continuous.comp ((((continuous_apply 0).comp ha').smul (hNc e0)).add
        (((continuous_apply 1).comp ha').smul (hNc e1)))⟩
  have hmemH2 : ∀ p : unitInterval × Icc (0:ℝ) T, ch (u (1 - p.1) p.2) ∈ leftEnergyComponent μ c :=
    fun p => (hch1 _ (humem _ ⟨by linarith [p.1.2.2], by linarith [p.1.2.1]⟩ p.2)).2.1
  have hH2 : ∀ p, H2 p ≠ 0 := fun p h => by
    rw [show H2 p = toC (Nmat M (ch (u (1 - p.1) p.2)) (a p.2)) from rfl, toC_eq_zero] at h
    exact ha0 _ (N_inj M geo (hmemH2 p) h)
  let f2 : C(Icc (0:ℝ) T, ℂ) := ⟨fun t => L1 (1, t), by fun_prop⟩
  have hf2 : ∀ t, exp (f2 t) = H2 (0, t) := by
    intro t
    show exp (L1 (1, t)) = toC (Nmat M (ch (u (1 - 0) t)) (a t))
    rw [hL1, sub_zero, hu1]
    show toC (lin2 (col0 1) (col1 1) (a t)) = _
    rw [hc01, hc11, ← N_lin]
  obtain ⟨L2, hL2, hL20⟩ := exists_log_lift_homotopy H2 hH2 f2 hf2
  -- the endpoint conditions do not depend on the homotopy parameter
  set Q : Prop := ∃ r : ℝ, 0 < r ∧ a T = r • a 0
  have hQ1 : ∀ l : unitInterval,
      (∃ r : ℝ, 0 < r ∧ exp (L1 (l, tT)) = r * exp (L1 (l, t0))) ↔ Q := fun l =>
    endpoint_iff (hdetI l) ((hL1 _).trans rfl) ((hL1 _).trans rfl)
  have hQ2 : ∀ l : unitInterval,
      (∃ r : ℝ, 0 < r ∧ exp (L2 (l, tT)) = r * exp (L2 (l, t0))) ↔ Q := by
    intro l
    have hpT : ch (u (1 - l) T) = ch (u (1 - l) 0) := by rw [huper]
    have hm' := hmemH2 (l, t0)
    refine endpoint_iff (N_det M geo hm').ne' ?_ ?_
    · rw [hL2]; show toC (Nmat M (ch (u (1 - l) 0)) (a 0)) = _; rw [← N_lin]
    · rw [hL2]; show toC (Nmat M (ch (u (1 - l) T)) (a T)) = _; rw [hpT, ← N_lin]
  -- the model winding, read on the stage-2 endpoint
  have hfin : 2 * Real.pi < (L2 (1, tT) - L2 (1, t0)).im := by
    set θ1 : ℝ → ℝ := fun t => (L2 (1, projIcc 0 T hT0 t)).im
    set θ2 : ℝ → ℝ := fun t => θb (σ t)
    have h1c : ContinuousOn θ1 (Icc 0 T) := (Complex.continuous_im.comp
      (L2.continuous.comp (continuous_const.prodMk continuous_projIcc))).continuousOn
    have h2c : ContinuousOn θ2 (Icc 0 T) :=
      ((Complex.continuous_im.comp hLbc).comp hσc).continuousOn
    have hexp : ∀ t ∈ Icc (0:ℝ) T, exp (θ1 t * I) = exp (θ2 t * I) := by
      intro t ht
      apply exp_im_eq
      rw [hL2, hLb]
      show toC (Nmat M (ch (u (1 - 1) (projIcc 0 T hT0 t))) (a (projIcc 0 T hT0 t))) = _
      rw [projIcc_of_mem hT0 ht, sub_self, hu0, ← hbσ]
    have := incr_eq_of_exp_eq hT0 h1c h2c hexp
    simp only [θ1, θ2, projIcc_left, projIcc_right] at this
    rw [Complex.sub_im]
    have e1 : (L2 (1, tT)).im - (L2 (1, t0)).im = θb T' - θb 0 := by
      have h0 : θb 0 = θb (σ 0) := by rw [hσ0]
      rw [h0]; exact this
    rw [e1]; exact hwind
  have hmid := homotopy_transfer t0 tT L2 Q hQ2 hfin
  rw [hL20, hL20] at hmid
  have hstart := homotopy_transfer t0 tT L1 Q hQ1 hmid
  rw [hL10, hL10] at hstart
  simpa [f1] using hstart

end

end RegPull


open BirkhoffGlobalSection in
theorem solution
    (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c)
    (M : RegularizationModel μ c) (S : Set Phase)
    (hS : IsDynamicallyConvexOn M.modelHamiltonian S) :
    IsDynamicallyConvexOn (leviCivitaHamiltonian μ c)
      (leftEnergyComponent μ c ∩ M.toModel ⁻¹' S) :=
  RegPull.main μ c hμ0 hμ1 hc M S hS

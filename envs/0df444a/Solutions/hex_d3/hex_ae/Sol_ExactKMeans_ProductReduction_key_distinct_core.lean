-- Prove2me | solution 1 for ExactKMeans.ProductReduction.key_distinct_core
-- status  : ACCEPTED   (prove)
-- author  : @milia
-- created : 2026-11-29T10:36:17.109464+00:00
-- url     : https://prove2.me/submissions/ad85d23d-42bf-4b0e-8532-ef543a3efc44

import Definitions.hex_27.hex_eb.Def_ExactKMeans_ProductReduction_Placement
import Theorems.hex_82.hex_56.Thm_ExactKMeans_ProductReduction_alpha_spec
import Theorems.hex_9f.hex_eb.Thm_ExactKMeans_ProductReduction_coordinate_frame_orthonormal
import Theorems.hex_8b.hex_e8.Thm_ExactKMeans_ProductReduction_local_frame_orthonormal
import Theorems.hex_31.hex_3f.Thm_ExactKMeans_ProductReduction_key_gen_estimate

open scoped BigOperators Classical
open Finset
open ExactKMeans.ProductReduction


open scoped BigOperators Classical
open Finset
open ExactKMeans.ProductReduction

namespace KMeansL17
variable (p : Parameters)

/-! ### Inner products in one local frame -/
section frame
variable (i : Fin p.a)

end frame

/-! ### Size facts -/

lemma N_ge : 2 * p.t ≤ p.N ∧ p.a ≤ p.N ∧ 6 ≤ p.N := by
  have ht := p.t_ge
  have hq := p.q_ge
  refine ⟨by unfold Parameters.N; exact Nat.mul_le_mul_right p.t hq, ?_, ?_⟩
  · unfold Parameters.N
    calc p.a = p.a * 1 * 1 := by ring
      _ ≤ p.a * p.b * p.t := Nat.mul_le_mul (Nat.mul_le_mul_left _ p.b_pos) (by omega)
  · unfold Parameters.N; nlinarith

lemma delta_small : (1 + (p.t : ℝ)) * p.delta ≤ p.N * p.delta ∧
    (1 + (p.t : ℝ)) * p.delta ≤ 1 / p.N := by
  obtain ⟨h1, -, h6⟩ := N_ge p
  have hN1 : (1 + (p.t : ℝ)) ≤ p.N := by
    have : (2 * p.t : ℝ) ≤ p.N := by exact_mod_cast h1
    have : (3 : ℝ) ≤ p.t := by exact_mod_cast p.t_ge
    linarith
  have hN : (6 : ℝ) ≤ p.N := by exact_mod_cast h6
  have hd : 0 < p.delta := by unfold Parameters.delta; positivity
  refine ⟨mul_le_mul_of_nonneg_right hN1 hd.le, ?_⟩
  unfold Parameters.delta
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (1 + (p.t : ℝ)) * p.N ≤ (p.N : ℝ) ^ 2 := by nlinarith
  have h3 : (p.N : ℝ) ^ 2 ≤ (p.N : ℝ) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  nlinarith

lemma delta_pos : 0 < p.delta := by
  have : (6 : ℝ) ≤ p.N := by exact_mod_cast (N_ge p).2.2
  unfold Parameters.delta; positivity

/-! ### The same-selector key pair -/
section same
variable (v : Candidate p) (h : v.1.1.1.1 = v.1.2.1.1)
include h

end same

lemma axis_norm : ‖axis p‖ = 1 := by
  have h := (local_frame_orthonormal p ⟨0, p.a_pos⟩).2.2.2.2
  rw [real_inner_self_eq_norm_sq] at h
  have := norm_nonneg (axis p); nlinarith

lemma origin_axis (i : Fin p.a) : inner ℝ (origin p i) (axis p) = 4 * ((i.val : ℝ) + 1) := by
  have h := (local_frame_orthonormal p i).2.2.2.2
  rw [origin, real_inner_smul_left, h, mul_one]

end KMeansL17


open scoped BigOperators Classical
open Finset
open ExactKMeans.ProductReduction

namespace KMeansL17
variable (p : Parameters)

/-! ### Coordinates of a point in the standard frame -/
section coords
variable (x : E p.d)

noncomputable def ξ (j : Fin p.b) : ℝ := inner ℝ x (e p j)
noncomputable def η (j : Fin p.b) : ℝ := inner ℝ x (ep p j)
noncomputable def ζ : ℝ := inner ℝ x (axis p)
noncomputable def Xc : ℝ := inner ℝ x (ebar p)
noncomputable def Yc : ℝ := inner ℝ x (epbar p)
noncomputable def ξt (j : Fin p.b) : ℝ := ξ p x j - Xc p x / Real.sqrt p.b
noncomputable def ηt (j : Fin p.b) : ℝ := η p x j - Yc p x / Real.sqrt p.b

lemma sqrtb_pos : 0 < Real.sqrt p.b := Real.sqrt_pos.mpr (by exact_mod_cast p.b_pos)

lemma Xc_eq : Xc p x = (∑ j, ξ p x j) / Real.sqrt p.b := by
  unfold Xc ξ ebar
  rw [inner_smul_right, inner_sum]; ring

lemma Yc_eq : Yc p x = (∑ j, η p x j) / Real.sqrt p.b := by
  unfold Yc η epbar
  rw [inner_smul_right, inner_sum]; ring

lemma sum_ξt : ∑ j, ξt p x j = 0 := by
  have hb : Real.sqrt p.b ^ 2 = p.b := Real.sq_sqrt (Nat.cast_nonneg _)
  have h0 := (sqrtb_pos p).ne'
  unfold ξt
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Xc_eq]
  field_simp
  rw [hb]; ring

lemma sum_ηt : ∑ j, ηt p x j = 0 := by
  have hb : Real.sqrt p.b ^ 2 = p.b := Real.sq_sqrt (Nat.cast_nonneg _)
  have h0 := (sqrtb_pos p).ne'
  unfold ηt
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Yc_eq]
  field_simp
  rw [hb]; ring

end coords

/-! ### Inner products of the standard frame -/

lemma inner_unit (j k : ℕ) (hj : j < p.d) (hk : k < p.d) :
    inner ℝ (unit p.d j) (unit p.d k) = if j = k then 1 else 0 := by
  unfold unit
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct]
  have hj' : ∀ x : Fin p.d, ((x : ℕ) = j) ↔ x = ⟨j, hj⟩ := fun x => by simp [Fin.ext_iff]
  simp [hj', Finset.sum_ite_eq']

lemma inner_unit_right (x : E p.d) (m : ℕ) (hm : m < p.d) : inner ℝ x (unit p.d m) = x ⟨m, hm⟩ := by
  unfold unit
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have hj' : ∀ k : Fin p.d, ((k : ℕ) = m) ↔ k = ⟨m, hm⟩ := fun k => by simp [Fin.ext_iff]
  simp [dotProduct, hj', Finset.sum_ite_eq']

lemma ξ_eq (x : E p.d) (j : Fin p.b) : ξ p x j = x ⟨2 * j.val, by have := j.isLt; unfold Parameters.d; omega⟩ :=
  inner_unit_right p x _ _
lemma η_eq (x : E p.d) (j : Fin p.b) : η p x j = x ⟨2 * j.val + 1, by have := j.isLt; unfold Parameters.d; omega⟩ :=
  inner_unit_right p x _ _
lemma ζ_eq (x : E p.d) : ζ p x = x ⟨2 * p.b, by unfold Parameters.d; omega⟩ :=
  inner_unit_right p x _ _

/-- Every point is the sum of its coordinate components. -/
lemma expand (x : E p.d) :
    x = ∑ j, (ξ p x j • e p j + η p x j • ep p j) + ζ p x • axis p := by
  ext k
  have hk : k.val < 2 * p.b + 1 := k.isLt
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
    ξ_eq, η_eq, ζ_eq]
  simp only [e, ep, axis, unit, PiLp.toLp_apply, mul_ite, mul_one, mul_zero]
  rcases Nat.even_or_odd' k.val with ⟨j, hj | hj⟩
  · by_cases hjb : j < p.b
    · rw [Finset.sum_eq_single ⟨j, hjb⟩]
      · rw [if_pos hj, if_neg (by omega), if_neg (by omega), add_zero, add_zero]
        exact congrArg x.ofLp (Fin.ext hj)
      · intro j' _ hj'
        have : j'.val ≠ j := fun h => hj' (Fin.ext h)
        rw [if_neg (by omega), if_neg (by omega)]; simp
      · simp
    · have hkb : k.val = 2 * p.b := by omega
      rw [Finset.sum_eq_zero]
      · rw [if_pos hkb, zero_add]
        exact congrArg x.ofLp (Fin.ext hkb)
      · intro j' _
        have := j'.isLt
        rw [if_neg (by omega), if_neg (by omega)]; simp
  · have hjb : j < p.b := by omega
    rw [Finset.sum_eq_single ⟨j, hjb⟩]
    · rw [if_neg (by omega), if_pos hj, if_neg (by omega), zero_add, add_zero]
      exact congrArg x.ofLp (Fin.ext hj)
    · intro j' _ hj'
      have : j'.val ≠ j := fun h => hj' (Fin.ext h)
      rw [if_neg (by omega), if_neg (by omega)]; simp
    · simp

/-! ### Norm and frame inner products in coordinates -/

lemma frame_facts : (∀ j, inner ℝ (e p j) (axis p) = 0) ∧ (∀ j, inner ℝ (ep p j) (axis p) = 0) ∧
    inner ℝ (axis p) (axis p) = 1 := by
  obtain ⟨-, -, -, h4, h5, -⟩ := coordinate_frame_orthonormal p
  exact ⟨fun j => (h4 j).1, fun j => (h4 j).2, h5⟩

lemma norm_sq_coords (x : E p.d) :
    ‖x‖ ^ 2 = ∑ j, (ξ p x j ^ 2 + η p x j ^ 2) + ζ p x ^ 2 := by
  obtain ⟨-, -, -, -, -, hP⟩ := coordinate_frame_orthonormal p
  obtain ⟨hea, hpa, haa⟩ := frame_facts p
  set u := ∑ j, (ξ p x j • e p j + η p x j • ep p j)
  have hua : inner ℝ u (axis p) = 0 := by
    simp only [u, sum_inner, inner_add_left, real_inner_smul_left, hea, hpa, mul_zero, add_zero,
      sum_const_zero]
  have haa' : ‖axis p‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, haa]
  conv_lhs => rw [expand p x]
  rw [norm_add_sq_real, real_inner_smul_right, hua, norm_smul, mul_pow, haa', Real.norm_eq_abs,
    sq_abs, hP]
  ring

lemma norm_sq_dev (x : E p.d) :
    ‖x‖ ^ 2 = ∑ j, (ξt p x j ^ 2 + ηt p x j ^ 2) + Xc p x ^ 2 + Yc p x ^ 2 + ζ p x ^ 2 := by
  have hb : Real.sqrt p.b ^ 2 = p.b := Real.sq_sqrt (Nat.cast_nonneg _)
  have h0 := (sqrtb_pos p).ne'
  rw [norm_sq_coords]
  have h1 : ∑ j, ξ p x j ^ 2 = ∑ j, ξt p x j ^ 2 + Xc p x ^ 2 := by
    have : ∀ j, ξ p x j = ξt p x j + Xc p x / Real.sqrt p.b := fun j => by unfold ξt; ring
    simp_rw [this, add_sq, sum_add_distrib, ← sum_mul, ← mul_sum, sum_ξt, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    linear_combination (-(Xc p x ^ 2)) * hb
  have h2 : ∑ j, η p x j ^ 2 = ∑ j, ηt p x j ^ 2 + Yc p x ^ 2 := by
    have : ∀ j, η p x j = ηt p x j + Yc p x / Real.sqrt p.b := fun j => by unfold ηt; ring
    simp_rw [this, add_sq, sum_add_distrib, ← sum_mul, ← mul_sum, sum_ηt, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    linear_combination (-(Yc p x ^ 2)) * hb
  rw [sum_add_distrib, h1, h2, sum_add_distrib]; ring

section frames
variable (x : E p.d) (i : Fin p.a) (j : Fin p.b)

lemma inner_ebar_axis : inner ℝ (ebar p) (axis p) = 0 ∧ inner ℝ (epbar p) (axis p) = 0 := by
  obtain ⟨hea, hpa, -⟩ := frame_facts p
  constructor <;> simp [ebar, epbar, inner_smul_left, sum_inner, hea, hpa]

lemma x_localE : inner ℝ x (localE p i j) =
    Real.cos (p.theta i) * ξt p x j + Real.sin (p.theta i) * ηt p x j +
      (Real.cos (p.theta i) * Xc p x - Real.sin (p.theta i) * Yc p x) / Real.sqrt p.b := by
  unfold localE localBar ξt ηt
  simp only [inner_add_right, inner_sub_right, inner_smul_right]
  unfold ξ η Xc Yc
  ring

lemma x_localEP : inner ℝ x (localEP p i j) =
    -Real.sin (p.theta i) * ξt p x j + Real.cos (p.theta i) * ηt p x j +
      (Real.sin p.beta * (Real.sin (p.theta i) * Xc p x + Real.cos (p.theta i) * Yc p x) +
        Real.cos p.beta * ζ p x) / Real.sqrt p.b := by
  unfold localEP localBarP ξt ηt
  simp only [inner_add_right, inner_sub_right, inner_smul_right]
  unfold ξ η Xc Yc ζ
  ring

lemma x_localBar : inner ℝ x (localBar p i) =
    Real.cos (p.theta i) * Xc p x - Real.sin (p.theta i) * Yc p x := by
  unfold localBar; simp only [inner_sub_right, inner_smul_right]; unfold Xc Yc; ring

lemma x_localBarP : inner ℝ x (localBarP p i) =
    Real.sin p.beta * (Real.sin (p.theta i) * Xc p x + Real.cos (p.theta i) * Yc p x) +
      Real.cos p.beta * ζ p x := by
  unfold localBarP; simp only [inner_add_right, inner_smul_right]; unfold Xc Yc ζ; ring

/-- Shifting along the axis changes only the axial coordinate. -/
lemma shift_coords (c : ℝ) :
    (∀ j, ξ p (x - c • axis p) j = ξ p x j) ∧ (∀ j, η p (x - c • axis p) j = η p x j) ∧
    Xc p (x - c • axis p) = Xc p x ∧ Yc p (x - c • axis p) = Yc p x ∧
    ζ p (x - c • axis p) = ζ p x - c := by
  obtain ⟨hea, hpa, haa⟩ := frame_facts p
  obtain ⟨hba, hpba⟩ := inner_ebar_axis p
  have hae : ∀ j, inner ℝ (axis p) (e p j) = 0 := fun j => by rw [real_inner_comm, hea]
  have hap : ∀ j, inner ℝ (axis p) (ep p j) = 0 := fun j => by rw [real_inner_comm, hpa]
  have hab : inner ℝ (axis p) (ebar p) = 0 := by rw [real_inner_comm, hba]
  have hapb : inner ℝ (axis p) (epbar p) = 0 := by rw [real_inner_comm, hpba]
  refine ⟨fun j => ?_, fun j => ?_, ?_, ?_, ?_⟩
  · simp [ξ, inner_sub_left, real_inner_smul_left, hae]
  · simp [η, inner_sub_left, real_inner_smul_left, hap]
  · simp [Xc, inner_sub_left, real_inner_smul_left, hab]
  · simp [Yc, inner_sub_left, real_inner_smul_left, hapb]
  · simp only [ζ, inner_sub_left, real_inner_smul_left, haa, mul_one]

end frames

end KMeansL17


open scoped BigOperators Classical
open Finset
open ExactKMeans.ProductReduction

namespace KMeansL17
variable (p : Parameters)

/-! ### Frame quantities of a point -/
section quant
variable (x : E p.d) (i : Fin p.a)

noncomputable def Vt (j : Fin p.b) : ℝ :=
  -Real.sin (p.theta i) * ξt p x j + Real.cos (p.theta i) * ηt p x j
noncomputable def Ut (j : Fin p.b) : ℝ :=
  Real.cos (p.theta i) * ξt p x j + Real.sin (p.theta i) * ηt p x j
noncomputable def mq : ℝ := Real.cos (p.theta i) * Xc p x - Real.sin (p.theta i) * Yc p x
noncomputable def Qq : ℝ :=
  Real.sin p.beta * (Real.sin (p.theta i) * Xc p x + Real.cos (p.theta i) * Yc p x) +
    Real.cos p.beta * ζ p x

lemma inner_LE (j : Fin p.b) : inner ℝ x (localE p i j) = Ut p x i j + mq p x i / Real.sqrt p.b := by
  rw [x_localE]; unfold Ut mq; ring
lemma inner_LP (j : Fin p.b) : inner ℝ x (localEP p i j) = Vt p x i j + Qq p x i / Real.sqrt p.b := by
  rw [x_localEP]; unfold Vt Qq; ring

lemma sum_Ut : ∑ j, Ut p x i j = 0 := by
  unfold Ut; rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_ξt, sum_ηt]; ring
lemma sum_Vt : ∑ j, Vt p x i j = 0 := by
  unfold Vt; rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_ξt, sum_ηt]; ring

lemma shift_quant (c : ℝ) :
    (∀ j, Vt p (x - c • axis p) i j = Vt p x i j) ∧ (∀ j, Ut p (x - c • axis p) i j = Ut p x i j) ∧
    mq p (x - c • axis p) i = mq p x i ∧
    Qq p (x - c • axis p) i = Qq p x i - Real.cos p.beta * c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := shift_coords p x c
  have e1 : ∀ j, ξt p (x - c • axis p) j = ξt p x j := fun j => by unfold ξt; rw [h1, h3]
  have e2 : ∀ j, ηt p (x - c • axis p) j = ηt p x j := fun j => by unfold ηt; rw [h2, h4]
  refine ⟨fun j => by unfold Vt; rw [e1, e2], fun j => by unfold Ut; rw [e1, e2],
    by unfold mq; rw [h3, h4], by unfold Qq; rw [h3, h4, h5]; ring⟩

end quant

/-! ### Rotated frames -/

lemma rot_rot (i : Fin p.a) (j k : Fin p.b) (x y : ℝ) :
    inner ℝ (rot p.alpha x (localE p i j) (localEP p i j))
      (rot p.alpha y (localE p i k) (localEP p i k)) =
      if j = k then Real.cos (2 * x * p.alpha - 2 * y * p.alpha) else 0 := by
  obtain ⟨hE, hP, hEP, -, -⟩ := local_frame_orthonormal p i
  have hPE : ∀ j k, inner ℝ (localEP p i j) (localE p i k) = 0 := fun j k => by
    rw [real_inner_comm]; exact hEP k j
  simp only [rot, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hE, hP, hEP, hPE]
  split_ifs
  · rw [Real.cos_sub]; ring
  · ring

lemma norm_rot_sum (i : Fin p.a) (y : Fin p.b → ℝ) :
    ‖∑ j, rot p.alpha (y j) (localE p i j) (localEP p i j)‖ ^ 2 = p.b := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, rot_rot]
  simp

lemma stateValue_zero (j : Fin p.b) : stateValue p (zeroState p j) = 0 := by
  obtain ⟨k, hk⟩ := p.t_odd
  unfold stateValue zeroState
  simp only
  have : p.t / 2 = k := by omega
  rw [this, hk]; push_cast; ring

/-- Pairing with a rotated frame sum where only one plane carries a nonzero state. -/
lemma inner_rot_sum (w : E p.d) (i : Fin p.a) (j0 : Fin p.b) (S : Fin p.b → Fin p.t)
    (hS : ∀ j, j ≠ j0 → stateValue p (S j) = 0) :
    inner ℝ w (∑ j, rot p.alpha (stateValue p (S j)) (localE p i j) (localEP p i j)) =
      Real.sqrt p.b * mq p w i +
        (Real.cos (2 * stateValue p (S j0) * p.alpha) - 1) * inner ℝ w (localE p i j0) +
        Real.sin (2 * stateValue p (S j0) * p.alpha) * inner ℝ w (localEP p i j0) := by
  have hb : Real.sqrt p.b ^ 2 = p.b := Real.sq_sqrt (Nat.cast_nonneg _)
  have h0 := (sqrtb_pos p).ne'
  rw [inner_sum]
  have hterm : ∀ j, inner ℝ w (rot p.alpha (stateValue p (S j)) (localE p i j) (localEP p i j)) =
      inner ℝ w (localE p i j) + (if j = j0 then
        (Real.cos (2 * stateValue p (S j0) * p.alpha) - 1) * inner ℝ w (localE p i j0) +
        Real.sin (2 * stateValue p (S j0) * p.alpha) * inner ℝ w (localEP p i j0) else 0) := by
    intro j
    unfold rot
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    split_ifs with hj
    · subst hj; ring
    · rw [hS j hj]; simp
  rw [sum_congr rfl fun j _ => hterm j, sum_add_distrib, sum_ite_eq', if_pos (mem_univ _)]
  simp_rw [inner_LE]
  rw [sum_add_distrib, sum_Ut, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  rw [hb]; ring

/-! ### The distinct-selector reduction -/
section distinct
variable (v : Candidate p) (hlt : v.1.1.1.1 < v.1.2.1.1)
include hlt

lemma i_ne : v.1.1.1.1 ≠ v.1.2.1.1 := ne_of_lt hlt

lemma origin_shift : origin p v.1.2.1.1 = origin p v.1.1.1.1 +
    (4 * ((v.1.2.1.1.val : ℝ) - v.1.1.1.1.val)) • axis p := by
  unfold origin; rw [← add_smul]; congr 1; ring

lemma ts1 (j : Fin p.b) : targetStates p v v.1.1.1.1 j =
    if j = v.1.1.1.2 then v.1.1.2 else zeroState p j := by
  unfold targetStates
  have hne : (v.1.1.1.1, j) ≠ v.1.2.1 := fun e => i_ne p v hlt (by have := congrArg Prod.fst e; simpa using this)
  rw [if_neg hne]
  by_cases hj : j = v.1.1.1.2
  · rw [if_pos (by rw [hj]), if_pos hj]
  · rw [if_neg (fun e => hj (by rw [← e])), if_neg hj]

lemma ts2 (j : Fin p.b) : targetStates p v v.1.2.1.1 j =
    if j = v.1.2.1.2 then v.1.2.2 else zeroState p j := by
  unfold targetStates
  have hne : (v.1.2.1.1, j) ≠ v.1.1.1 := fun e => i_ne p v hlt (by have := congrArg Prod.fst e; simpa using this.symm)
  rw [if_neg hne]
  by_cases hj : j = v.1.2.1.2
  · rw [if_pos (by rw [hj]), if_pos hj]
  · rw [if_neg (fun e => hj (by rw [← e])), if_neg hj]

end distinct
end KMeansL17


open scoped BigOperators Classical
open Finset
open ExactKMeans.ProductReduction

namespace KMeansL17
variable (p : Parameters)

lemma a_pos' : (0 : ℝ) < p.a := by exact_mod_cast p.a_pos
lemma b_ge' : (1 : ℝ) ≤ p.b := by exact_mod_cast p.b_pos
lemma t_ge' : (3 : ℝ) ≤ p.t := by exact_mod_cast p.t_ge
lemma N_eq : (p.N : ℝ) = p.a * p.b * p.t := by unfold Parameters.N; push_cast; ring

/-! ### Selector angles -/

lemma sθ (i : Fin p.a) : Real.sin (p.theta i) = ((i.val : ℝ) + 1) / (p.a : ℝ) ^ 2 := by
  have ha := a_pos' p
  have hi : (i.val : ℝ) + 1 ≤ p.a := by exact_mod_cast i.isLt
  have ha1 : (1 : ℝ) ≤ p.a := by exact_mod_cast p.a_pos
  unfold Parameters.theta
  apply Real.sin_arcsin
  · have : 0 ≤ ((i.val : ℝ) + 1) / (p.a : ℝ) ^ 2 := by positivity
    linarith
  · rw [div_le_one (by positivity)]; nlinarith only [hi, ha1]

lemma sθ_nonneg (i : Fin p.a) : 0 ≤ Real.sin (p.theta i) := by
  rw [sθ]; have := a_pos' p; positivity

lemma sθ_le (i : Fin p.a) : Real.sin (p.theta i) ≤ 1 / p.a := by
  have ha := a_pos' p
  have hi : (i.val : ℝ) + 1 ≤ p.a := by exact_mod_cast i.isLt
  rw [sθ, div_le_div_iff₀ (by positivity) ha]; nlinarith only [hi, ha]

lemma cθ_eq (i : Fin p.a) : Real.cos (p.theta i) = Real.sqrt (1 - Real.sin (p.theta i) ^ 2) := by
  unfold Parameters.theta; rw [Real.cos_arcsin, ← Parameters.theta, sθ]

lemma cθ_nonneg (i : Fin p.a) : 0 ≤ Real.cos (p.theta i) := by rw [cθ_eq]; exact Real.sqrt_nonneg _

lemma cθ_anti (i k : Fin p.a) (h : i.val ≤ k.val) : Real.cos (p.theta k) ≤ Real.cos (p.theta i) := by
  rw [cθ_eq, cθ_eq]
  apply Real.sqrt_le_sqrt
  have h1 : Real.sin (p.theta i) ≤ Real.sin (p.theta k) := by
    rw [sθ, sθ]; have := a_pos' p
    have : (i.val : ℝ) ≤ k.val := by exact_mod_cast h
    gcongr
  have := pow_le_pow_left₀ (sθ_nonneg p i) h1 2
  linarith

section pair
variable (i k : Fin p.a)

lemma two_le_a (hik : i.val < k.val) : (2 : ℝ) ≤ p.a := by
  have : 2 ≤ p.a := by have := k.isLt; omega
  exact_mod_cast this

/-- `sin(θ_k − θ_i) ≥ (k − i)/a²`. -/
lemma spsi_ge (hik : i.val < k.val) : ((k.val : ℝ) - i.val) / (p.a : ℝ) ^ 2 ≤
    Real.sin (p.theta k) * Real.cos (p.theta i) - Real.cos (p.theta k) * Real.sin (p.theta i) := by
  set s₁ := Real.sin (p.theta i); set s₂ := Real.sin (p.theta k)
  set c₁ := Real.cos (p.theta i); set c₂ := Real.cos (p.theta k)
  have hs : s₂ - s₁ = ((k.val : ℝ) - i.val) / (p.a : ℝ) ^ 2 := by
    simp only [s₁, s₂, sθ]; ring
  rw [← hs]
  have h1 : s₁ ^ 2 + c₁ ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have h2 : s₂ ^ 2 + c₂ ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hc : c₂ ≤ c₁ := cθ_anti p i k hik.le
  have hs0 : (0:ℝ) ≤ ((k.val : ℝ) - i.val) / (p.a : ℝ) ^ 2 := by
    have : (i.val : ℝ) ≤ k.val := by exact_mod_cast hik.le
    have := a_pos' p
    apply div_nonneg
    · linarith
    · positivity
  have hs12 : s₁ ≤ s₂ := by linarith
  have hs1 : 0 ≤ s₁ := sθ_nonneg p i
  have hc2 : 0 ≤ c₂ := cθ_nonneg p k
  have hc1' : c₁ ≤ 1 := Real.cos_le_one _
  have hc2' : c₂ ≤ 1 := Real.cos_le_one _
  -- s₁(1−c₂) ≥ s₂(1−c₁), proved after multiplying by (1+c₁)(1+c₂)
  have key : s₂ * (1 - c₁) ≤ s₁ * (1 - c₂) := by
    have e1 : (1 - c₁) * (1 + c₁) = s₁ ^ 2 := by linarith
    have e2 : (1 - c₂) * (1 + c₂) = s₂ ^ 2 := by linarith
    have hc1 : 0 ≤ c₁ := cθ_nonneg p i
    have hpos : 0 < (1 + c₁) * (1 + c₂) := mul_pos (by linarith) (by linarith)
    have : s₂ * (1 - c₁) * ((1 + c₁) * (1 + c₂)) ≤ s₁ * (1 - c₂) * ((1 + c₁) * (1 + c₂)) := by
      have l : s₂ * (1 - c₁) * ((1 + c₁) * (1 + c₂)) = s₂ * s₁ ^ 2 * (1 + c₂) := by
        rw [← e1]; ring
      have r : s₁ * (1 - c₂) * ((1 + c₁) * (1 + c₂)) = s₁ * s₂ ^ 2 * (1 + c₁) := by
        rw [← e2]; ring
      rw [l, r]
      have : 0 ≤ s₁ * s₂ := mul_nonneg hs1 (by linarith)
      have h12 : s₁ * (1 + c₂) ≤ s₂ * (1 + c₁) :=
        mul_le_mul hs12 (by linarith) (by linarith) (by linarith)
      have := mul_le_mul_of_nonneg_left h12 this
      linarith
    exact le_of_mul_le_mul_right this hpos
  linarith [key]

lemma spsi_le (hik : i.val < k.val) : Real.sin (p.theta k) * Real.cos (p.theta i) - Real.cos (p.theta k) * Real.sin (p.theta i) ≤ 1 / 2 := by
  have h1 := sθ_le p k
  have ha := two_le_a p i k hik
  have : 1 / (p.a : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have := sθ_nonneg p k; have := sθ_nonneg p i; have := cθ_nonneg p k
  have := mul_le_mul_of_nonneg_left (Real.cos_le_one (p.theta i)) (sθ_nonneg p k)
  have := mul_nonneg (cθ_nonneg p k) (sθ_nonneg p i)
  linarith

lemma cpsi_nonneg : 0 ≤ Real.cos (p.theta k) * Real.cos (p.theta i) + Real.sin (p.theta k) * Real.sin (p.theta i) := by
  have := sθ_nonneg p k; have := sθ_nonneg p i; have := cθ_nonneg p k; have := cθ_nonneg p i
  positivity

lemma psi_pyth : (Real.sin (p.theta k) * Real.cos (p.theta i) - Real.cos (p.theta k) * Real.sin (p.theta i)) ^ 2 +
    (Real.cos (p.theta k) * Real.cos (p.theta i) + Real.sin (p.theta k) * Real.sin (p.theta i)) ^ 2 = 1 := by
  have h1 := Real.sin_sq_add_cos_sq (p.theta i)
  have h2 := Real.sin_sq_add_cos_sq (p.theta k)
  linear_combination (Real.sin (p.theta k) ^ 2 + Real.cos (p.theta k) ^ 2) * h1 + h2

lemma cpsi_le_one : Real.cos (p.theta k) * Real.cos (p.theta i) + Real.sin (p.theta k) * Real.sin (p.theta i) ≤ 1 := by
  have := psi_pyth p i k
  nlinarith only [this, sq_nonneg (Real.sin (p.theta k) * Real.cos (p.theta i) - Real.cos (p.theta k) * Real.sin (p.theta i))]

end pair

/-! ### β -/

lemma sβ : Real.sin p.beta = 1 / (4 * (p.a : ℝ) ^ 2 * Real.sqrt p.b) := by
  have ha : (1 : ℝ) ≤ p.a := by exact_mod_cast p.a_pos
  have hb : 1 ≤ Real.sqrt p.b := by rw [Real.one_le_sqrt]; exact b_ge' p
  unfold Parameters.beta
  apply Real.sin_arcsin
  · have : 0 ≤ 1 / (4 * (p.a : ℝ) ^ 2 * Real.sqrt p.b) := by positivity
    linarith
  · rw [div_le_one (by positivity)]; nlinarith only [ha, hb]

lemma sβ_pos : 0 < Real.sin p.beta := by
  rw [sβ]; have := a_pos' p; have : 0 < Real.sqrt p.b := Real.sqrt_pos.mpr (by linarith [b_ge' p])
  positivity

lemma cβ_nonneg : 0 ≤ Real.cos p.beta := by
  unfold Parameters.beta; rw [Real.cos_arcsin]; exact Real.sqrt_nonneg _

/-! ### α, r and the rotation angles -/

lemma N_pos : (6 : ℝ) ≤ p.N := by
  have : 6 ≤ p.N := by
    unfold Parameters.N
    have := p.q_ge; have := p.t_ge
    nlinarith only [p.q_ge, p.t_ge]
  exact_mod_cast this

lemma t_le_N : (p.t : ℝ) ≤ p.N := by
  rw [N_eq]; have := b_ge' p; have := t_ge' p
  have : (1 : ℝ) ≤ p.a := by exact_mod_cast p.a_pos
  have h1 : (1 : ℝ) ≤ p.a * p.b := by nlinarith only [this, b_ge' p]
  nlinarith only [h1, t_ge' p]

lemma lam_ge : (p.N : ℝ) ^ 12 / 2 ≤ p.lam := by
  have hN := N_pos p
  have ht := t_le_N p
  have hle : p.t ≤ p.N ^ 12 := by
    have : (p.t : ℝ) ≤ (p.N : ℝ) ^ 12 := ht.trans (le_self_pow₀ (by linarith) (by norm_num))
    exact_mod_cast this
  have : (p.lam : ℝ) = (p.N : ℝ) ^ 12 - p.t + 1 := by
    unfold Parameters.lam; rw [Nat.cast_add, Nat.cast_sub hle]; push_cast; ring
  rw [this]
  have : (p.N : ℝ) ≤ (p.N : ℝ) ^ 12 / 2 := by
    have : (p.N : ℝ) ^ 2 ≤ (p.N : ℝ) ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith only [this, hN]
  linarith

lemma lam_le : (p.lam : ℝ) ≤ (p.N : ℝ) ^ 12 := by
  have hN := N_pos p
  have hle : p.t ≤ p.N ^ 12 := by
    have : (p.t : ℝ) ≤ (p.N : ℝ) ^ 12 := (t_le_N p).trans (le_self_pow₀ (by linarith) (by norm_num))
    exact_mod_cast this
  have : (p.lam : ℝ) = (p.N : ℝ) ^ 12 - p.t + 1 := by
    unfold Parameters.lam; rw [Nat.cast_add, Nat.cast_sub hle]; push_cast; ring
  rw [this]; linarith [t_ge' p]

lemma alpha_le : p.alpha ≤ 2 / (p.N : ℝ) ^ 12 := by
  obtain ⟨h0, -, h2, -⟩ := alpha_spec p
  have hl := lam_ge p
  have hN := N_pos p
  have hl0 : 0 < (p.lam : ℝ) := lt_of_lt_of_le (by positivity) hl
  rw [le_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left hl h0.le
  linarith

/-- ε = (t−1)α bounds every rotation angle used by the key system. -/
lemma phi_le (s : Fin p.t) : |2 * stateValue p s * p.alpha| ≤ ((p.t : ℝ) - 1) * p.alpha := by
  obtain ⟨h0, -⟩ := alpha_spec p
  unfold stateValue
  have hs : (s.val : ℝ) + 1 ≤ p.t := by exact_mod_cast s.isLt
  have hs0 : (0 : ℝ) ≤ s.val := Nat.cast_nonneg _
  rw [abs_mul, abs_of_pos h0, abs_mul, abs_two]
  apply mul_le_mul_of_nonneg_right _ h0.le
  have : |(s.val : ℝ) - ((p.t : ℝ) - 1) / 2| ≤ ((p.t : ℝ) - 1) / 2 := by
    rw [abs_le]; constructor <;> linarith
  linarith

lemma r_bound : p.r * Real.sqrt p.b ≤ 101 / 100 := by
  obtain ⟨h0, -, h2, hl, hsin, -⟩ := alpha_spec p
  have hN := N_pos p
  have hb : 0 < Real.sqrt p.b := Real.sqrt_pos.mpr (by linarith [b_ge' p])
  have hla := lam_le p
  have hal := alpha_le p
  have ht := t_le_N p
  -- cos((t−1)α) ≥ 1 − ((t−1)α)²/2 ≥ 100/101
  have hx : ((p.t : ℝ) - 1) * p.alpha ≤ 1 / 10 := by
    have : ((p.t : ℝ) - 1) * p.alpha ≤ p.N * (2 / (p.N : ℝ) ^ 12) := by
      apply mul_le_mul (by linarith) hal h0.le (by linarith)
    have h2' : (p.N : ℝ) * (2 / (p.N : ℝ) ^ 12) ≤ 1 / 10 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (p.N : ℝ) ^ 3 ≤ (p.N : ℝ) ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have : (p.N : ℝ) ^ 3 = p.N * (p.N * p.N) := by ring
      have h36 : 36 ≤ (p.N : ℝ) * p.N := by nlinarith only [hN]
      have := mul_le_mul_of_nonneg_left h36 (by linarith : (0:ℝ) ≤ p.N)
      linarith
    linarith
  have hx0 : 0 ≤ ((p.t : ℝ) - 1) * p.alpha := mul_nonneg (by linarith [t_ge' p]) h0.le
  have hcos := @Real.one_sub_sq_div_two_le_cos (((p.t : ℝ) - 1) * p.alpha)
  have hc : (100 : ℝ) / 101 ≤ (p.lam : ℝ) * Real.sin p.alpha := by
    rw [hl]; nlinarith only [hcos, hx, hx0]
  have hN12 : 100 / 101 ≤ (p.N : ℝ) ^ 12 * Real.sin p.alpha := by
    have := mul_le_mul_of_nonneg_right hla hsin.le; linarith
  unfold Parameters.r
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
  have := mul_le_mul_of_nonneg_left hN12 hb.le
  linarith

end KMeansL17


open scoped BigOperators Classical
open Finset
open ExactKMeans.ProductReduction

namespace KMeansL17
variable (p : Parameters)

/-! ### Pure algebra of two rotated frames -/
section alg
variable (s₁ c₁ s₂ c₂ ξ η : ℝ) (h₁ : s₁ ^ 2 + c₁ ^ 2 = 1) (h₂ : s₂ ^ 2 + c₂ ^ 2 = 1)

lemma I1 (h₁ : s₁ ^ 2 + c₁ ^ 2 = 1) : (s₂ * c₁ - c₂ * s₁) * (c₁ * ξ + s₁ * η) =
    (c₂ * c₁ + s₂ * s₁) * (-s₁ * ξ + c₁ * η) - (-s₂ * ξ + c₂ * η) := by
  linear_combination (s₂ * ξ - c₂ * η) * h₁

lemma I2 (h₂ : s₂ ^ 2 + c₂ ^ 2 = 1) : (s₂ * c₁ - c₂ * s₁) * (c₂ * ξ + s₂ * η) =
    (-s₁ * ξ + c₁ * η) - (c₂ * c₁ + s₂ * s₁) * (-s₂ * ξ + c₂ * η) := by
  linear_combination (c₁ * η - s₁ * ξ) * h₂

lemma I3 (h₁ : s₁ ^ 2 + c₁ ^ 2 = 1) : (c₁ * ξ + s₁ * η) ^ 2 + (-s₁ * ξ + c₁ * η) ^ 2 = ξ ^ 2 + η ^ 2 := by
  linear_combination (ξ ^ 2 + η ^ 2) * h₁

end alg

/-- A function constant off one index. -/
lemma sum_split (f : Fin p.b → ℝ) (j₀ : Fin p.b) (c : ℝ) (h : ∀ j, j ≠ j₀ → f j = c) :
    ∑ j, f j = f j₀ + ((p.b : ℝ) - 1) * c ∧ ∑ j, f j ^ 2 = f j₀ ^ 2 + ((p.b : ℝ) - 1) * c ^ 2 := by
  have hcard : ((univ.erase j₀).card : ℝ) = (p.b : ℝ) - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.cast_sub p.b_pos]
    simp
  constructor
  · rw [← add_sum_erase _ _ (mem_univ j₀), sum_congr rfl (fun j hj => h j (ne_of_mem_erase hj)),
      sum_const, nsmul_eq_mul, hcard]
  · rw [← add_sum_erase _ _ (mem_univ j₀),
      sum_congr rfl (fun j hj => by rw [h j (ne_of_mem_erase hj)]), sum_const, nsmul_eq_mul, hcard]

/-! ### The general (affine) distinct-selector system -/
section distinct
variable (v : Candidate p)

noncomputable def W1 : E p.d := ∑ j, rot p.alpha (stateValue p (targetStates p v v.1.1.1.1 j))
  (localE p v.1.1.1.1 j) (localEP p v.1.1.1.1 j)
noncomputable def W2 : E p.d := ∑ j, rot p.alpha (stateValue p (targetStates p v v.1.2.1.1 j))
  (localE p v.1.2.1.1 j) (localEP p v.1.2.1.1 j)
noncomputable def Δv : ℝ := (v.1.2.1.1.val : ℝ) - v.1.1.1.1.val
noncomputable def φ1 : ℝ := 2 * stateValue p v.1.1.2 * p.alpha
noncomputable def φ2 : ℝ := 2 * stateValue p v.1.2.2 * p.alpha

def GenSys (y : E p.d) (δ₁ δ₂ T : ℝ) : Prop :=
  inner ℝ y (rotp p.alpha (stateValue p v.1.1.2) (localE p v.1.1.1.1 v.1.1.1.2)
    (localEP p v.1.1.1.1 v.1.1.1.2)) = δ₁ ∧
  inner ℝ (y - T • axis p) (rotp p.alpha (stateValue p v.1.2.2) (localE p v.1.2.1.1 v.1.2.1.2)
    (localEP p v.1.2.1.1 v.1.2.1.2)) = δ₂ - Real.sqrt p.b * Real.cos p.beta * T ∧
  (∀ j, j ≠ v.1.1.1.2 → inner ℝ y (localEP p v.1.1.1.1 j) = 0) ∧
  (∀ j, j ≠ v.1.2.1.2 → inner ℝ (y - T • axis p) (localEP p v.1.2.1.1 j) = 0) ∧
  4 * Δv p v * (ζ p y - T / 2) =
    -(p.r / Real.sqrt p.b) * (inner ℝ y (W1 p v) + inner ℝ (y - T • axis p) (W2 p v))

/-- Deviations in a frame where all off-designated `LP`-pairings vanish. -/
lemma Vt_formula (y : E p.d) (i : Fin p.a) (j₀ : Fin p.b)
    (h : ∀ j, j ≠ j₀ → inner ℝ y (localEP p i j) = 0) :
    (∀ j, j ≠ j₀ → Vt p y i j = -(Qq p y i / Real.sqrt p.b)) ∧
    Vt p y i j₀ = ((p.b : ℝ) - 1) * (Qq p y i / Real.sqrt p.b) ∧
    inner ℝ y (localEP p i j₀) = Real.sqrt p.b * Qq p y i ∧
    ∑ j, Vt p y i j ^ 2 = ((p.b : ℝ) - 1) * Qq p y i ^ 2 := by
  have hb : Real.sqrt p.b ^ 2 = p.b := Real.sq_sqrt (Nat.cast_nonneg _)
  have h0 := (sqrtb_pos p).ne'
  have hoff : ∀ j, j ≠ j₀ → Vt p y i j = -(Qq p y i / Real.sqrt p.b) := fun j hj => by
    have := h j hj; rw [inner_LP] at this; linarith
  obtain ⟨hs1, hs2⟩ := sum_split p (Vt p y i) j₀ _ hoff
  have hj0 : Vt p y i j₀ = ((p.b : ℝ) - 1) * (Qq p y i / Real.sqrt p.b) := by
    have := sum_Vt p y i; linarith
  refine ⟨hoff, hj0, ?_, ?_⟩
  · rw [inner_LP, hj0]; field_simp; rw [hb]; ring
  · rw [hs2, hj0]; field_simp; rw [hb]; ring

end distinct
/-! ### Pure-real bounds for `U` and `M` -/

lemma P_bound {sβ cβ P q ω T : ℝ} (hsβ : 0 < sβ) (hcβ0 : 0 ≤ cβ) (hcβ1 : cβ ≤ 1) (hT : 0 ≤ T)
    (h : sβ * P = q - cβ * ω - cβ * (T / 2) ∨ sβ * P = q - cβ * ω + cβ * (T / 2)) :
    sβ * |P| ≤ |q| + |ω| + T / 2 := by
  have h1 : |cβ * ω| ≤ |ω| := by
    rw [abs_mul, abs_of_nonneg hcβ0]
    have := mul_le_mul_of_nonneg_right hcβ1 (abs_nonneg ω); linarith
  have h2 : cβ * (T / 2) ≤ T / 2 := by
    have := mul_le_mul_of_nonneg_right hcβ1 (by linarith : (0:ℝ) ≤ T / 2); linarith
  have h3 : 0 ≤ cβ * (T / 2) := by positivity
  rw [← abs_of_pos hsβ, ← abs_mul]
  rcases h with h | h <;> rw [h]
  · calc |q - cβ * ω - cβ * (T / 2)| ≤ |q - cβ * ω| + |cβ * (T / 2)| := abs_sub _ _
      _ ≤ |q| + |cβ * ω| + cβ * (T / 2) := by rw [abs_of_nonneg h3]; linarith [abs_sub q (cβ * ω)]
      _ ≤ _ := by linarith
  · calc |q - cβ * ω + cβ * (T / 2)| ≤ |q - cβ * ω| + |cβ * (T / 2)| := abs_add_le _ _
      _ ≤ |q| + |cβ * ω| + cβ * (T / 2) := by rw [abs_of_nonneg h3]; linarith [abs_sub q (cβ * ω)]
      _ ≤ _ := by linarith

/-! ### Smallness of the rotation parameters -/

section smallsec
variable {a b t N : ℝ} (ha : 2 ≤ a) (hb : 1 ≤ b) (ht : 3 ≤ t) (hN : N = a * b * t)
include ha hb ht hN

end smallsec

section gen
variable (v : Candidate p)

noncomputable def sψv : ℝ := Real.sin (p.theta v.1.2.1.1) * Real.cos (p.theta v.1.1.1.1) -
  Real.cos (p.theta v.1.2.1.1) * Real.sin (p.theta v.1.1.1.1)
noncomputable def cψv : ℝ := Real.cos (p.theta v.1.2.1.1) * Real.cos (p.theta v.1.1.1.1) +
  Real.sin (p.theta v.1.2.1.1) * Real.sin (p.theta v.1.1.1.1)
noncomputable def Hsv : ℝ := 1 / (sψv p v * Real.sin p.beta)
noncomputable def Gv : ℝ := Hsv p v / Real.sqrt p.b + Real.sqrt p.b * ((p.a : ℝ) ^ 2 / Δv p v)

lemma inner_rotp (x u w : E p.d) (s : ℝ) :
    inner ℝ x (rotp p.alpha s u w) = Real.cos (2 * s * p.alpha) * inner ℝ x w -
      Real.sin (2 * s * p.alpha) * inner ℝ x u := by
  unfold rotp; rw [inner_add_right, inner_smul_right, inner_smul_right]; ring

lemma Vt_abs (y : E p.d) (i : Fin p.a) (j₀ : Fin p.b)
    (h : ∀ j, j ≠ j₀ → inner ℝ y (localEP p i j) = 0) (j : Fin p.b) :
    |Vt p y i j| ≤ (Real.sqrt (p.b : ℝ)) * |Qq p y i| := by
  obtain ⟨hoff, hj0, -, -⟩ := Vt_formula p y i j₀ h
  have hb : (Real.sqrt (p.b : ℝ)) ^ 2 = p.b := Real.sq_sqrt (Nat.cast_nonneg _)
  have hsb := sqrtb_pos p
  have hb1 := b_ge' p
  by_cases hj : j = j₀
  · rw [hj, hj0, abs_mul, abs_div, abs_of_pos hsb, abs_of_nonneg (by linarith)]
    rw [mul_div_assoc', div_le_iff₀ hsb]
    have := mul_le_mul_of_nonneg_right (show ((p.b : ℝ) - 1) ≤ (Real.sqrt (p.b : ℝ)) * (Real.sqrt (p.b : ℝ)) by nlinarith only [hb])
      (abs_nonneg (Qq p y i))
    linarith
  · rw [hoff j hj, abs_neg, abs_div, abs_of_pos hsb, div_le_iff₀ hsb]
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (Real.sqrt (p.b : ℝ)) * (Real.sqrt (p.b : ℝ)) by nlinarith only [hb, hb1])
      (abs_nonneg (Qq p y i))
    linarith

variable (hlt : v.1.1.1.1 < v.1.2.1.1)
include hlt

lemma Δ_ge : 1 ≤ Δv p v := by
  unfold Δv
  have : (v.1.1.1.1.val : ℝ) + 1 ≤ v.1.2.1.1.val := by exact_mod_cast hlt
  linarith

lemma sψ_pos : 0 < sψv p v := by
  have h := spsi_ge p v.1.1.1.1 v.1.2.1.1 hlt
  have : 0 < ((v.1.2.1.1.val : ℝ) - v.1.1.1.1.val) / (p.a : ℝ) ^ 2 := by
    have := Δ_ge p v hlt; unfold Δv at this; have := a_pos' p; positivity
  unfold sψv; linarith

lemma sψ_a : 1 ≤ sψv p v * ((p.a : ℝ) ^ 2 / Δv p v) := by
  have h := spsi_ge p v.1.1.1.1 v.1.2.1.1 hlt
  have hΔ := Δ_ge p v hlt
  have ha := a_pos' p
  have e : ((v.1.2.1.1.val : ℝ) - v.1.1.1.1.val) / (p.a : ℝ) ^ 2 * ((p.a : ℝ) ^ 2 / Δv p v) = 1 := by
    unfold Δv at hΔ ⊢; field_simp
  rw [← e]; apply mul_le_mul_of_nonneg_right h; positivity

lemma Hs_le : Hsv p v ≤ 4 * (p.a : ℝ) ^ 4 * (Real.sqrt (p.b : ℝ)) / Δv p v := by
  have hs := sψ_pos p v hlt
  have hsa := sψ_a p v hlt
  have hΔ := Δ_ge p v hlt
  have ha := a_pos' p
  have hsb := sqrtb_pos p
  unfold Hsv; rw [sβ, div_le_div_iff₀ (by positivity) (by linarith)]
  have e : 4 * (p.a : ℝ) ^ 4 * (Real.sqrt (p.b : ℝ)) * (sψv p v * (1 / (4 * (p.a : ℝ) ^ 2 * (Real.sqrt (p.b : ℝ))))) =
      sψv p v * ((p.a : ℝ) ^ 2 / Δv p v) * Δv p v := by field_simp
  rw [e]
  have := mul_le_mul_of_nonneg_right hsa (by linarith : (0:ℝ) ≤ Δv p v)
  linarith

lemma Hs_pos : 0 < Hsv p v := by
  unfold Hsv; have := sψ_pos p v hlt; have := sβ_pos p; positivity

lemma G_le : Gv p v ≤ 5 * (p.a : ℝ) ^ 4 * (Real.sqrt (p.b : ℝ)) := by
  have hΔ := Δ_ge p v hlt
  have ha : (1 : ℝ) ≤ p.a := by exact_mod_cast p.a_pos
  have hsb1 : 1 ≤ (Real.sqrt (p.b : ℝ)) := by rw [Real.one_le_sqrt]; exact b_ge' p
  have hH := Hs_le p v hlt
  unfold Gv
  have h1 : Hsv p v / (Real.sqrt (p.b : ℝ)) ≤ 4 * (p.a : ℝ) ^ 4 := by
    rw [div_le_iff₀ (by linarith)]
    have : 4 * (p.a : ℝ) ^ 4 * (Real.sqrt (p.b : ℝ)) / Δv p v ≤ 4 * (p.a : ℝ) ^ 4 * (Real.sqrt (p.b : ℝ)) := div_le_self (by positivity) hΔ
    linarith
  have h2 : (Real.sqrt (p.b : ℝ)) * ((p.a : ℝ) ^ 2 / Δv p v) ≤ (Real.sqrt (p.b : ℝ)) * (p.a : ℝ) ^ 4 := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have : (p.a : ℝ) ^ 2 / Δv p v ≤ (p.a : ℝ) ^ 2 := div_le_self (by positivity) hΔ
    have : (p.a : ℝ) ^ 2 ≤ (p.a : ℝ) ^ 4 := pow_le_pow_right₀ ha (by norm_num)
    linarith
  have : 4 * (p.a : ℝ) ^ 4 ≤ 4 * (p.a : ℝ) ^ 4 * (Real.sqrt (p.b : ℝ)) := le_mul_of_one_le_right (by positivity) hsb1
  have : (Real.sqrt (p.b : ℝ)) * (p.a : ℝ) ^ 4 = (p.a : ℝ) ^ 4 * (Real.sqrt (p.b : ℝ)) := by ring
  linarith

lemma G_pos : 0 ≤ Gv p v := by
  unfold Gv; have := Hs_pos p v hlt; have := Δ_ge p v hlt; have := sqrtb_pos p; positivity

end gen
section gen2
variable (v : Candidate p) (hlt : v.1.1.1.1 < v.1.2.1.1) (y : E p.d) (δ₁ δ₂ T : ℝ)
  (hg : GenSys p v y δ₁ δ₂ T)

end gen2
section gen3
variable (v : Candidate p) (hlt : v.1.1.1.1 < v.1.2.1.1) (y : E p.d) (δ₁ δ₂ T : ℝ)
  (hT : 0 ≤ T) (hg : GenSys p v y δ₁ δ₂ T)

/-- `P`-coordinates of the mean part. -/
noncomputable def Pc (i : Fin p.a) : ℝ :=
  Real.sin (p.theta i) * Xc p y + Real.cos (p.theta i) * Yc p y

lemma m1_id : sψv p v * mq p y v.1.1.1.1 = Pc p y v.1.2.1.1 - cψv p v * Pc p y v.1.1.1.1 := by
  have h₁ := Real.sin_sq_add_cos_sq (p.theta v.1.1.1.1)
  unfold sψv cψv mq Pc
  linear_combination (Real.sin (p.theta v.1.2.1.1) * Xc p y + Real.cos (p.theta v.1.2.1.1) * Yc p y) * h₁

lemma m2_id : sψv p v * mq p y v.1.2.1.1 = cψv p v * Pc p y v.1.2.1.1 - Pc p y v.1.1.1.1 := by
  have h₂ := Real.sin_sq_add_cos_sq (p.theta v.1.2.1.1)
  unfold sψv cψv mq Pc
  linear_combination (-(Real.sin (p.theta v.1.1.1.1) * Xc p y + Real.cos (p.theta v.1.1.1.1) * Yc p y)) * h₂

lemma Ut1_id (j : Fin p.b) : sψv p v * Ut p y v.1.1.1.1 j = cψv p v * Vt p y v.1.1.1.1 j - Vt p y v.1.2.1.1 j := by
  unfold sψv cψv Ut Vt
  exact I1 _ _ _ _ _ _ (Real.sin_sq_add_cos_sq _)

lemma Ut2_id (j : Fin p.b) : sψv p v * Ut p y v.1.2.1.1 j = Vt p y v.1.1.1.1 j - cψv p v * Vt p y v.1.2.1.1 j := by
  unfold sψv cψv Ut Vt
  exact I2 _ _ _ _ _ _ (Real.sin_sq_add_cos_sq _)

lemma Q1_id : Real.sin p.beta * Pc p y v.1.1.1.1 =
    Qq p y v.1.1.1.1 - Real.cos p.beta * (ζ p y - T / 2) - Real.cos p.beta * (T / 2) := by
  unfold Qq Pc; ring

lemma Q2_id : Real.sin p.beta * Pc p y v.1.2.1.1 =
    Qq p (y - T • axis p) v.1.2.1.1 - Real.cos p.beta * (ζ p y - T / 2) + Real.cos p.beta * (T / 2) := by
  rw [(shift_quant p y v.1.2.1.1 T).2.2.2]; unfold Qq Pc; ring

lemma abs_comb {c A B : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : |c * A - B| ≤ |A| + |B| ∧ |A - c * B| ≤ |A| + |B| := by
  have h1 : |c * A| ≤ |A| := by rw [abs_mul, abs_of_nonneg hc0]; nlinarith [abs_nonneg A]
  have h2 : |c * B| ≤ |B| := by rw [abs_mul, abs_of_nonneg hc0]; nlinarith [abs_nonneg B]
  exact ⟨(abs_sub _ _).trans (by linarith), (abs_sub _ _).trans (by linarith)⟩

include hlt hT hg

end gen3
section assemble
variable (v : Candidate p) (hlt : v.1.1.1.1 < v.1.2.1.1)

noncomputable def εv : ℝ := ((p.t : ℝ) - 1) * p.alpha
noncomputable def κv : ℝ := 1 / (1000 * (p.a : ℝ) * p.N)

lemma eps_le : εv p ≤ 2 * (p.t : ℝ) / (p.N : ℝ) ^ 12 := by
  obtain ⟨h0, -⟩ := alpha_spec p
  have := alpha_le p
  have ht := t_ge' p
  unfold εv
  calc ((p.t : ℝ) - 1) * p.alpha ≤ (p.t : ℝ) * (2 / (p.N : ℝ) ^ 12) :=
        mul_le_mul (by linarith) this h0.le (by linarith)
    _ = _ := by ring

lemma eps_nonneg : 0 ≤ εv p := by
  obtain ⟨h0, -⟩ := alpha_spec p; unfold εv; have := t_ge' p
  exact mul_nonneg (by linarith) h0.le

lemma phi_facts (φ : ℝ) (s : Fin p.t) (hφ : φ = 2 * stateValue p s * p.alpha) :
    |Real.sin φ| ≤ εv p ∧ 1 - εv p ^ 2 / 2 ≤ Real.cos φ ∧ Real.cos φ ≤ 1 := by
  have h := phi_le p s
  rw [← hφ] at h
  refine ⟨Real.abs_sin_le_abs.trans h, ?_, Real.cos_le_one _⟩
  have h2 : φ ^ 2 ≤ εv p ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have := @Real.one_sub_sq_div_two_le_cos φ
  linarith

end assemble
end KMeansL17


namespace KMeansL17
variable (p : Parameters)

lemma Qq_eq (x : E p.d) (i : Fin p.a) : Qq p x i = inner ℝ x (localBarP p i) := by
  rw [x_localBarP]; rfl

section genC
variable (v : Candidate p) (hlt : v.1.1.1.1 < v.1.2.1.1)
include hlt

lemma smalls :
    εv p ≤ κv p ∧ κv p ≤ 1 / 10 ^ 4 ∧ εv p * Gv p v ≤ κv p ∧
    p.r * Hsv p v * (εv p * Gv p v) ≤ κv p ∧ p.r * Hsv p v * εv p ^ 2 ≤ κv p ∧
    Hsv p v * (εv p * Gv p v) ≤ κv p ∧ Hsv p v * εv p ^ 2 ≤ κv p ∧
    (p.a : ℝ) ^ 4 * (εv p * Gv p v) ≤ κv p :=
  (key_gen_estimate p v 0 0 0 0 hlt le_rfl (by simp) (by simp) (by simp) (by simp) (by simp)).2

lemma gen_C (y : E p.d) (δ₁ δ₂ T : ℝ) (hT : 0 ≤ T) (hg : GenSys p v y δ₁ δ₂ T) :
    |Qq p y v.1.1.1.1| + |Qq p (y - T • axis p) v.1.2.1.1| + |ζ p y - T / 2| ≤
      3 * T + (4 + 2 * (p.r * Hsv p v)) * (|δ₁| + |δ₂|) ∧
    |ζ p y - T / 2| ≤ p.r * Hsv p v * (1 + εv p ^ 2) * (|δ₁| + |δ₂|) / (2 * Δv p v * Real.sqrt p.b) +
      3 * κv p * (2 * (|Qq p y v.1.1.1.1| + |Qq p (y - T • axis p) v.1.2.1.1| + |ζ p y - T / 2|) + T) ∧
    |Qq p y v.1.1.1.1| ≤ 2 * (|δ₁| + κv p *
      (2 * (|Qq p y v.1.1.1.1| + |Qq p (y - T • axis p) v.1.2.1.1| + |ζ p y - T / 2|) + T)) ∧
    |Qq p (y - T • axis p) v.1.2.1.1| ≤ T * (1 + εv p ^ 2) + 2 * (|δ₂| + κv p *
      (2 * (|Qq p y v.1.1.1.1| + |Qq p (y - T • axis p) v.1.2.1.1| + |ζ p y - T / 2|) + T)) ∧
    |Qq p y v.1.1.1.1 - Qq p (y - T • axis p) v.1.2.1.1 - Real.cos p.beta * T| ≤
      (1 + εv p ^ 2) * (|δ₁| + |δ₂| + 2 * (εv p * Gv p v *
        (2 * (|Qq p y v.1.1.1.1| + |Qq p (y - T • axis p) v.1.2.1.1| + |ζ p y - T / 2|) + T))) /
          Real.sqrt p.b + T * εv p ^ 2 := by
  have h := (key_gen_estimate p v y δ₁ δ₂ T hlt hT hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2).1
  simp only [← Qq_eq] at h
  exact h

end genC
end KMeansL17


open scoped BigOperators Classical
open Finset
open ExactKMeans.ProductReduction

namespace KMeansL17
variable (p : Parameters)


section normdec
variable (v : Candidate p) (y : E p.d)

lemma XY_id : Xc p y ^ 2 + Yc p y ^ 2 = Pc p y v.1.1.1.1 ^ 2 + mq p y v.1.1.1.1 ^ 2 := by
  have h := Real.sin_sq_add_cos_sq (p.theta v.1.1.1.1)
  unfold Pc mq
  linear_combination (-(Xc p y ^ 2 + Yc p y ^ 2)) * h

/-- Norm of a point shifted along the axis, in the frame of the first selector. -/
lemma norm_dec (c : ℝ) : ‖y - c • axis p‖ ^ 2 =
    ∑ j, Ut p y v.1.1.1.1 j ^ 2 + ∑ j, Vt p y v.1.1.1.1 j ^ 2 + (Pc p y v.1.1.1.1 ^ 2 + mq p y v.1.1.1.1 ^ 2) + (ζ p y - c) ^ 2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := shift_coords p y c
  rw [norm_sq_dev, h3, h4, h5]
  have e1 : ∀ j, ξt p (y - c • axis p) j = ξt p y j := fun j => by unfold ξt; rw [h1, h3]
  have e2 : ∀ j, ηt p (y - c • axis p) j = ηt p y j := fun j => by unfold ηt; rw [h2, h4]
  simp_rw [e1, e2]
  have e3 : ∀ j, ξt p y j ^ 2 + ηt p y j ^ 2 = Ut p y v.1.1.1.1 j ^ 2 + Vt p y v.1.1.1.1 j ^ 2 := fun j => by
    unfold Ut Vt; rw [I3 _ _ _ _ (Real.sin_sq_add_cos_sq _)]
  rw [sum_congr rfl (fun j _ => e3 j), sum_add_distrib, ← XY_id]
  ring

variable (hlt : v.1.1.1.1 < v.1.2.1.1) (δ₁ δ₂ T : ℝ) (hg : GenSys p v y δ₁ δ₂ T)
include hlt hg

lemma Ut_sum : sψv p v ^ 2 * ∑ j, Ut p y v.1.1.1.1 j ^ 2 ≤
    2 * ((p.b : ℝ) - 1) * (Qq p y v.1.1.1.1 ^ 2 + Qq p (y - T • axis p) v.1.2.1.1 ^ 2) := by
  obtain ⟨-, -, g3, g4, -⟩ := hg
  obtain ⟨-, -, -, hs1⟩ := Vt_formula p y v.1.1.1.1 v.1.1.1.2 g3
  obtain ⟨-, -, -, hs2⟩ := Vt_formula p (y - T • axis p) v.1.2.1.1 v.1.2.1.2 g4
  have hV := (shift_quant p y v.1.2.1.1 T).1
  simp_rw [hV] at hs2
  have hc0 : 0 ≤ cψv p v := cpsi_nonneg p v.1.1.1.1 v.1.2.1.1
  have hc1 : cψv p v ≤ 1 := cpsi_le_one p v.1.1.1.1 v.1.2.1.1
  have hj : ∀ j, (sψv p v * Ut p y v.1.1.1.1 j) ^ 2 ≤ 2 * Vt p y v.1.1.1.1 j ^ 2 + 2 * Vt p y v.1.2.1.1 j ^ 2 := fun j => by
    rw [Ut1_id]
    have : (cψv p v * Vt p y v.1.1.1.1 j) ^ 2 ≤ Vt p y v.1.1.1.1 j ^ 2 := by
      rw [mul_pow]; have h1 : cψv p v ^ 2 ≤ 1 := by nlinarith only [hc0, hc1]
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (Vt p y v.1.1.1.1 j)); linarith
    nlinarith only [this, sq_nonneg (cψv p v * Vt p y v.1.1.1.1 j + Vt p y v.1.2.1.1 j)]
  calc sψv p v ^ 2 * ∑ j, Ut p y v.1.1.1.1 j ^ 2 = ∑ j, (sψv p v * Ut p y v.1.1.1.1 j) ^ 2 := by
        rw [mul_sum]; congr 1; ext j; ring
    _ ≤ ∑ j, (2 * Vt p y v.1.1.1.1 j ^ 2 + 2 * Vt p y v.1.2.1.1 j ^ 2) := sum_le_sum fun j _ => hj j
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hs1, hs2]; ring

lemma Vt_sum : ∑ j, Vt p y v.1.1.1.1 j ^ 2 = ((p.b : ℝ) - 1) * Qq p y v.1.1.1.1 ^ 2 := by
  obtain ⟨-, -, g3, -, -⟩ := hg
  exact (Vt_formula p y v.1.1.1.1 v.1.1.1.2 g3).2.2.2

end normdec

section homog
variable (v : Candidate p) (hlt : v.1.1.1.1 < v.1.2.1.1)
include hlt

theorem homog_zero (y : E p.d) (hg : GenSys p v y 0 0 0) : y = 0 := by
  have h1 := (gen_C p v hlt y 0 0 0 le_rfl hg).1
  simp only [abs_zero, add_zero, mul_zero, zero_smul, sub_zero, zero_div] at h1
  have a1 := abs_nonneg (Qq p y v.1.1.1.1)
  have a2 := abs_nonneg (Qq p y v.1.2.1.1)
  have a3 := abs_nonneg (ζ p y)
  have hq1 : Qq p y v.1.1.1.1 = 0 := abs_eq_zero.mp (le_antisymm (by linarith) a1)
  have hq2' : Qq p y v.1.2.1.1 = 0 := abs_eq_zero.mp (le_antisymm (by linarith) a2)
  have hq2 : Qq p (y - (0:ℝ) • axis p) v.1.2.1.1 = 0 := by rw [zero_smul, sub_zero]; exact hq2'
  have hz' : ζ p y = 0 := abs_eq_zero.mp (le_antisymm (by linarith) a3)
  have hz : ζ p y - 0 / 2 = 0 := by rw [hz']; ring
  have hsβ := sβ_pos p
  have hP1 : Pc p y v.1.1.1.1 = 0 := by
    have := Q1_id p v y 0; rw [hq1, hz] at this
    have : Real.sin p.beta * Pc p y v.1.1.1.1 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hsβ.ne'
  have hP2 : Pc p y v.1.2.1.1 = 0 := by
    have := Q2_id p v y 0; rw [hq2, hz] at this
    have : Real.sin p.beta * Pc p y v.1.2.1.1 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hsβ.ne'
  have hs := sψ_pos p v hlt
  have hm : mq p y v.1.1.1.1 = 0 := by
    have := m1_id p v y; rw [hP1, hP2] at this
    have : sψv p v * mq p y v.1.1.1.1 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hs.ne'
  have hU := Ut_sum p v y hlt 0 0 0 hg
  rw [hq1, hq2] at hU
  have hU0 : ∑ j, Ut p y v.1.1.1.1 j ^ 2 ≤ 0 := by
    have : sψv p v ^ 2 * ∑ j, Ut p y v.1.1.1.1 j ^ 2 ≤ 0 := by linarith
    have h2 : 0 < sψv p v ^ 2 := by positivity
    by_contra hc; push_neg at hc; nlinarith only [this, h2, hc]
  have hV := Vt_sum p v y hlt 0 0 0 hg
  rw [hq1] at hV
  have hn := norm_dec p v y 0
  rw [zero_smul, sub_zero, hV, hP1, hm, hz'] at hn
  have : ‖y‖ ^ 2 ≤ 0 := by rw [hn]; linarith
  have : ‖y‖ = 0 := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm this (sq_nonneg _))
  exact norm_eq_zero.mp this

end homog
/-! ### Existence of a solution of the key equations -/

noncomputable def lf (w : E p.d) : E p.d →ₗ[ℝ] ℝ where
  toFun x := inner ℝ x w
  map_add' x y := inner_add_left x y w
  map_smul' c x := by simp [real_inner_smul_left]

section exist
variable (v : Candidate p)

noncomputable def ρ1 : E p.d := rotp p.alpha (stateValue p v.1.1.2) (localE p v.1.1.1.1 v.1.1.1.2) (localEP p v.1.1.1.1 v.1.1.1.2)
noncomputable def ρ2 : E p.d := rotp p.alpha (stateValue p v.1.2.2) (localE p v.1.2.1.1 v.1.2.1.2) (localEP p v.1.2.1.1 v.1.2.1.2)
noncomputable def zv : E p.d := (4 * Δv p v) • axis p + (p.r / (Real.sqrt (p.b : ℝ))) • (W1 p v + W2 p v)

noncomputable def Φ : E p.d →ₗ[ℝ] (Fin p.b → ℝ) × (Fin p.b → ℝ) × ℝ :=
  (LinearMap.pi fun j => lf p (if j = v.1.1.1.2 then ρ1 p v else localEP p v.1.1.1.1 j)).prod
    ((LinearMap.pi fun j => lf p (if j = v.1.2.1.2 then ρ2 p v else localEP p v.1.2.1.1 j)).prod (lf p (zv p v)))

lemma Φ_apply (x : E p.d) : Φ p v x =
    (fun j => inner ℝ x (if j = v.1.1.1.2 then ρ1 p v else localEP p v.1.1.1.1 j),
     fun j => inner ℝ x (if j = v.1.2.1.2 then ρ2 p v else localEP p v.1.2.1.1 j), inner ℝ x (zv p v)) := rfl

lemma inner_zv (x : E p.d) : inner ℝ x (zv p v) =
    4 * Δv p v * ζ p x + p.r / (Real.sqrt (p.b : ℝ)) * (inner ℝ x (W1 p v) + inner ℝ x (W2 p v)) := by
  unfold zv ζ; rw [inner_add_right, inner_smul_right, inner_smul_right, inner_add_right]

variable (hlt : v.1.1.1.1 < v.1.2.1.1)
include hlt

lemma Φ_injective : Function.Injective (Φ p v) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  rw [Φ_apply] at hx
  have h1 := fun j => congrFun (congrArg Prod.fst hx) j
  have h2 := fun j => congrFun (congrArg (fun z => z.2.1) hx) j
  have h3 := congrArg (fun z => z.2.2) hx
  simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at h1 h2 h3
  apply homog_zero p v hlt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := h1 v.1.1.1.2; rw [if_pos rfl] at this; exact this
  · have := h2 v.1.2.1.2; rw [if_pos rfl] at this; simp only [zero_smul, sub_zero, mul_zero]; exact this
  · intro j hj; have := h1 j; rw [if_neg hj] at this; exact this
  · intro j hj; have := h2 j; rw [if_neg hj] at this; simp only [zero_smul, sub_zero]; exact this
  · rw [inner_zv] at h3; simp only [zero_smul, sub_zero, zero_div, sub_zero]; linarith

lemma Φ_surjective : Function.Surjective (Φ p v) := by
  rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  · exact Φ_injective p v hlt
  · rw [finrank_euclideanSpace_fin, Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun,
      Module.finrank_self]
    unfold Parameters.d; ring

end exist
section keyeq
variable (v : Candidate p) (hlt : v.1.1.1.1 < v.1.2.1.1)

lemma desig_false : designated p v (targetStates p v) false =
    origin p v.1.1.1.1 + (-(p.r / (Real.sqrt (p.b : ℝ)))) • W1 p v := by
  unfold designated reference W1; simp only [Bool.false_eq_true, ↓reduceIte, sign]; congr 2; ring

lemma desig_true : designated p v (targetStates p v) true = origin p v.1.2.1.1 + (p.r / (Real.sqrt (p.b : ℝ))) • W2 p v := by
  unfold designated reference W2; simp only [↓reduceIte, sign]; congr 2; ring

include hlt

lemma O2_eq : origin p v.1.2.1.1 = origin p v.1.1.1.1 + (4 * Δv p v) • axis p := by
  rw [origin_shift p v hlt]; unfold Δv; rfl

lemma zv_eq : designated p v (targetStates p v) true - designated p v (targetStates p v) false = zv p v := by
  rw [desig_true, desig_false, O2_eq p v hlt]; unfold zv
  module

theorem key_exists (sg : Bool) : ∃ x, KeyEquations p v sg x := by
  set O₁ := origin p v.1.1.1.1
  set O₂ := origin p v.1.2.1.1
  set Dt := designated p v (targetStates p v) true
  set Df := designated p v (targetStates p v) false
  obtain ⟨x, hx⟩ := Φ_surjective p v hlt
    (fun j => if j = v.1.1.1.2 then sign sg * p.delta + inner ℝ O₁ (ρ1 p v) else inner ℝ O₁ (localEP p v.1.1.1.1 j),
     fun j => if j = v.1.2.1.2 then (-(p.t : ℝ) * p.delta - 4 * ((v.1.2.1.1.val : ℝ) - v.1.1.1.1.val) * (Real.sqrt (p.b : ℝ)) * Real.cos p.beta) +
        inner ℝ O₂ (ρ2 p v) else inner ℝ O₂ (localEP p v.1.2.1.1 j),
     (‖Dt‖ ^ 2 - ‖Df‖ ^ 2) / 2)
  rw [Φ_apply] at hx
  have h1 := fun j => congrFun (congrArg Prod.fst hx) j
  have h2 := fun j => congrFun (congrArg (fun z => z.2.1) hx) j
  have h3 := congrArg (fun z => z.2.2) hx
  simp only at h1 h2 h3
  refine ⟨x, ?_⟩
  dsimp only [KeyEquations]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := h1 v.1.1.1.2; rw [if_pos rfl, if_pos rfl] at this
    rw [inner_sub_left]; unfold ρ1 at this; linarith
  · have := h2 v.1.2.1.2; rw [if_pos rfl, if_pos rfl] at this
    rw [inner_sub_left]; unfold ρ2 at this; linarith
  · intro i j hi hn1 hn2
    rcases hi with hi | hi <;> subst hi
    · have hj : j ≠ v.1.1.1.2 := fun e => hn1 (by rw [e])
      have := h1 j; rw [if_neg hj, if_neg hj] at this
      rw [inner_sub_left]; simp only [O₁] at this; linarith
    · have hj : j ≠ v.1.2.1.2 := fun e => hn2 (by rw [e])
      have := h2 j; rw [if_neg hj, if_neg hj] at this
      rw [inner_sub_left]; simp only [O₂] at this; linarith
  · have hz : inner ℝ x Dt - inner ℝ x Df = (‖Dt‖ ^ 2 - ‖Df‖ ^ 2) / 2 := by
      rw [← inner_sub_right, zv_eq p v hlt]; exact h3
    rw [norm_sub_sq_real, norm_sub_sq_real]; linarith

theorem key_gensys (sg : Bool) (x : E p.d) (hx : KeyEquations p v sg x) :
    GenSys p v (x - origin p v.1.1.1.1) (sign sg * p.delta) (-(p.t : ℝ) * p.delta) (4 * Δv p v) := by
  dsimp only [KeyEquations] at hx
  obtain ⟨k1, k2, k3, k4⟩ := hx
  have hw : x - origin p v.1.1.1.1 - (4 * Δv p v) • axis p = x - origin p v.1.2.1.1 := by
    rw [O2_eq p v hlt, sub_sub]
  have hne := i_ne p v hlt
  refine ⟨k1, ?_, ?_, ?_, ?_⟩
  · rw [hw, k2]; unfold Δv; ring
  · intro j hj
    exact k3 v.1.1.1.1 j (Or.inl rfl) (fun e => hj (by rw [Prod.ext_iff] at e; exact e.2))
      (fun e => hne (by rw [Prod.ext_iff] at e; exact e.1))
  · intro j hj; rw [hw]
    exact k3 v.1.2.1.1 j (Or.inr rfl) (fun e => hne (by rw [Prod.ext_iff] at e; exact e.1.symm))
      (fun e => hj (by rw [Prod.ext_iff] at e; exact e.2))
  · rw [desig_false, desig_true] at k4
    set y := x - origin p v.1.1.1.1
    set ρ := p.r / (Real.sqrt (p.b : ℝ))
    set T := 4 * Δv p v
    have ex1 : x - (origin p v.1.1.1.1 + (-ρ) • W1 p v) = y + ρ • W1 p v := by
      simp only [y, neg_smul, sub_add_eq_sub_sub, sub_neg_eq_add]
    have ex2 : x - (origin p v.1.2.1.1 + ρ • W2 p v) = (y - T • axis p) - ρ • W2 p v := by
      rw [← sub_sub, ← hw]
    rw [ex1, ex2] at k4
    have nW1 : ‖W1 p v‖ ^ 2 = p.b := norm_rot_sum p v.1.1.1.1 _
    have nW2 : ‖W2 p v‖ ^ 2 = p.b := norm_rot_sum p v.1.2.1.1 _
    have na : ‖axis p‖ = 1 := axis_norm p
    rw [norm_add_sq_real y, norm_sub_sq_real (y - T • axis p), norm_sub_sq_real y (T • axis p), norm_smul, norm_smul,
      norm_smul, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, mul_pow, mul_pow,
      mul_pow, nW1, nW2, na, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at k4
    unfold ζ
    linear_combination (1 / 2 : ℝ) * k4

end keyeq
end KMeansL17


open scoped BigOperators Classical
open Finset
open ExactKMeans.ProductReduction

namespace KMeansL17
variable (p : Parameters)


/-! ### Numerical facts about δ -/

lemma D_facts : (1 + (p.t : ℝ)) * p.delta ≤ 1 / p.N ∧
    (p.a : ℝ) ^ 4 * ((1 + (p.t : ℝ)) * p.delta) ≤ 1 / (20 * p.N) ∧
    p.delta ≤ 1 / (1000 * p.N) ∧ 0 ≤ p.delta := by
  have hN := N_pos p
  have hN0 : (0 : ℝ) < p.N := by linarith
  have ht := t_ge' p
  have hb := b_ge' p
  have ha := a_pos' p
  have hd : p.delta = 1 / (p.N : ℝ) ^ 5 := rfl
  have hN5 : (p.N : ℝ) ^ 5 = (p.N : ℝ) ^ 4 * p.N := by ring
  -- 20 a⁴ (1+t) ≤ N⁴
  have h4 : 20 * (p.a : ℝ) ^ 4 * (1 + (p.t : ℝ)) ≤ (p.N : ℝ) ^ 4 := by
    rw [N_eq]
    have hb4 : (1 : ℝ) ≤ (p.b : ℝ) ^ 4 := one_le_pow₀ hb
    have ht3 : (27 : ℝ) ≤ (p.t : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) ht 3; norm_num at this; linarith
    have ht4 : 20 * (1 + (p.t : ℝ)) ≤ (p.b : ℝ) ^ 4 * (p.t : ℝ) ^ 4 := by
      have : (p.t : ℝ) ^ 4 = p.t * p.t ^ 3 := by ring
      have h27 : 27 * (p.t : ℝ) ≤ (p.t : ℝ) ^ 4 := by
        have := mul_le_mul_of_nonneg_left ht3 (by linarith : (0:ℝ) ≤ p.t); linarith
      have := mul_le_mul_of_nonneg_right hb4 (by positivity : (0:ℝ) ≤ (p.t : ℝ) ^ 4)
      linarith
    have : ((p.a : ℝ) * p.b * p.t) ^ 4 = (p.a : ℝ) ^ 4 * ((p.b : ℝ) ^ 4 * (p.t : ℝ) ^ 4) := by ring
    rw [this]
    have : 0 ≤ (p.a : ℝ) ^ 4 := by positivity
    have := mul_le_mul_of_nonneg_left ht4 this
    linarith
  have hN4 : (1296 : ℝ) ≤ (p.N : ℝ) ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6) hN 4; norm_num at this; linarith
  refine ⟨(delta_small p).2, ?_, ?_, ?_⟩
  · rw [hd, hN5, mul_one_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right h4 hN0.le
    linarith
  · rw [hd, hN5, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right (show (1000:ℝ) ≤ (p.N : ℝ) ^ 4 by linarith) hN0.le
    linarith
  · rw [hd]; positivity


/-! ### Pure numeric steps (n stands for 1/N) -/
section pure
variable {n Δ D X S T W κ ε sq : ℝ}

lemma nS (hc : S ≤ 3 * T + (4 + 2 * X) * D) (hT : T = 4 * Δ) (hXD : X * D ≤ 101 / 500 * n)
    (hD : D ≤ n) (hn : n ≤ 1 / 6) (hΔ : 1 ≤ Δ) : S ≤ 13 * Δ := by
  have : (4 + 2 * X) * D = 4 * D + 2 * (X * D) := by ring
  linarith

lemma nκW (hκΔ : κ * Δ ≤ 1 / 1000 * n) (hW : W ≤ 30 * Δ) (hκ : 0 ≤ κ) : κ * W ≤ 3 / 100 * n := by
  have := mul_le_mul_of_nonneg_left hW hκ
  linarith

lemma nω {ω : ℝ} (hc : |ω| ≤ X * (1 + ε ^ 2) * D / (2 * Δ * sq) + 3 * (κ * W))
    (hXD : X * D ≤ 101 / 500 * n) (hε : ε ^ 2 ≤ 1 / 10 ^ 8) (hΔ : 1 ≤ Δ) (hsq : 1 ≤ sq)
    (hXD0 : 0 ≤ X * D) (hκW : κ * W ≤ 3 / 100 * n) : |ω| ≤ 1 / 5 * n := by
  have h2 : 2 ≤ 2 * Δ * sq := by nlinarith only [hΔ, hsq]
  have hε0 : 0 ≤ ε ^ 2 := sq_nonneg _
  have h1 : X * (1 + ε ^ 2) * D / (2 * Δ * sq) ≤ X * D * (1 + ε ^ 2) / 2 := by
    rw [show X * (1 + ε ^ 2) * D = X * D * (1 + ε ^ 2) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) h2
  have h3 : X * D * (1 + ε ^ 2) ≤ 101 / 500 * n * (1 + 1 / 10 ^ 8) :=
    mul_le_mul hXD (by linarith) (by positivity) (by linarith)
  linarith

lemma nq1 {q δ : ℝ} (hc : |q| ≤ 2 * (δ + κ * W)) (hδ : δ ≤ 1 / 1000 * n) (hκW : κ * W ≤ 3 / 100 * n)
    (hn : n ≤ 1 / 6) : |q| ≤ 1 / 50 := by linarith

lemma nq2 {q td : ℝ} (hc : |q| ≤ T * (1 + ε ^ 2) + 2 * (td + κ * W)) (hT : T = 4 * Δ)
    (hε : ε ^ 2 ≤ 1 / 10 ^ 8) (htd : td ≤ n) (hκW : κ * W ≤ 3 / 100 * n) (hn : n ≤ 1 / 6)
    (hΔ : 1 ≤ Δ) : |q| ≤ 22 / 5 * Δ := by
  have : T * (1 + ε ^ 2) ≤ T * (1 + 1 / 10 ^ 8) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

lemma nd {Hs d εG HB HE : ℝ} (hc : Hs * |d| ≤ (1 + ε ^ 2) * (HB * D + 2 * (HB * εG * W)) + HE * T)
    (hε : ε ^ 2 ≤ 1 / 10 ^ 8) (hBD : HB * D ≤ 1 / 5 * n) (hBG : HB * εG ≤ 4 * κ)
    (hκW : κ * W ≤ 3 / 100 * n) (hE : HE * T ≤ κ * T) (hκT : κ * T ≤ 4 / 1000 * n) (hn : n ≤ 1 / 6)
    (hW : 0 ≤ W) (hA0 : 0 ≤ HB * D + 2 * (HB * εG * W)) : Hs * |d| ≤ 1 / 10 := by
  have h1 : HB * εG * W ≤ 4 * κ * W := mul_le_mul_of_nonneg_right hBG hW
  have hA : HB * D + 2 * (HB * εG * W) ≤ (1 / 5 + 24 / 100) * n := by linarith
  have h2 : (1 + ε ^ 2) * (HB * D + 2 * (HB * εG * W)) ≤ (1 + 1 / 10 ^ 8) * ((1 / 5 + 24 / 100) * n) :=
    mul_le_mul (by linarith) hA hA0 (by norm_num)
  have hn0 : 0 ≤ n := by
    by_contra h; push_neg at h; linarith
  linarith

end pure

/-! ### Core numerical bounds for a key solution -/
section keynum
variable (v : Candidate p) (hlt : v.1.1.1.1 < v.1.2.1.1)
include hlt

lemma Δ_le : Δv p v ≤ p.a := by
  unfold Δv
  have : (v.1.2.1.1.val : ℝ) + 1 ≤ p.a := by exact_mod_cast v.1.2.1.1.isLt
  have : (0 : ℝ) ≤ v.1.1.1.1.val := Nat.cast_nonneg _
  linarith

lemma κΔ : κv p * Δv p v ≤ 1 / (1000 * p.N) := by
  have hN := N_pos p
  have ha := a_pos' p
  unfold κv
  rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_right (Δ_le p v hlt) (by positivity : (0:ℝ) ≤ 1000 * p.N)
  linarith

lemma rHs_le : p.r * Hsv p v ≤ 101 / 25 * (p.a : ℝ) ^ 4 / Δv p v := by
  obtain ⟨-, -, -, -, -, hr0⟩ := alpha_spec p
  have hH := Hs_le p v hlt
  have hr := r_bound p
  have hΔ := Δ_ge p v hlt
  calc p.r * Hsv p v ≤ p.r * (4 * (p.a : ℝ) ^ 4 * (Real.sqrt (p.b : ℝ)) / Δv p v) := mul_le_mul_of_nonneg_left hH hr0.le
    _ = 4 * (p.a : ℝ) ^ 4 * (p.r * (Real.sqrt (p.b : ℝ))) / Δv p v := by ring
    _ ≤ 4 * (p.a : ℝ) ^ 4 * (101 / 100) / Δv p v := by
        gcongr
    _ = _ := by ring

lemma Hs_sb : Hsv p v / (Real.sqrt (p.b : ℝ)) ≤ 4 * (p.a : ℝ) ^ 4 := by
  have hH := Hs_le p v hlt
  have hΔ := Δ_ge p v hlt
  have hsb := sqrtb_pos p
  rw [div_le_iff₀ hsb]
  have : 4 * (p.a : ℝ) ^ 4 * (Real.sqrt (p.b : ℝ)) / Δv p v ≤ 4 * (p.a : ℝ) ^ 4 * (Real.sqrt (p.b : ℝ)) :=
    div_le_self (by have := a_pos' p; positivity) hΔ
  linarith

variable (sg : Bool) (x : E p.d) (hx : KeyEquations p v sg x)
include hx

lemma abs_sign_delta : |sign sg * p.delta| = p.delta := by
  have := (D_facts p).2.2.2
  cases sg <;> simp [sign, abs_of_nonneg this]

theorem core_raw :
    let y := x - origin p v.1.1.1.1
    let T := 4 * Δv p v
    let S := |Qq p y v.1.1.1.1| + |Qq p (y - T • axis p) v.1.2.1.1| + |ζ p y - T / 2|
    let D := p.delta + p.t * p.delta
    S ≤ 3 * T + (4 + 2 * (p.r * Hsv p v)) * D ∧
    |ζ p y - T / 2| ≤ p.r * Hsv p v * (1 + εv p ^ 2) * D / (2 * Δv p v * (Real.sqrt (p.b : ℝ))) + 3 * (κv p * (2 * S + T)) ∧
    |Qq p y v.1.1.1.1| ≤ 2 * (p.delta + κv p * (2 * S + T)) ∧
    |Qq p (y - T • axis p) v.1.2.1.1| ≤ T * (1 + εv p ^ 2) + 2 * (p.t * p.delta + κv p * (2 * S + T)) ∧
    |Qq p y v.1.1.1.1 - Qq p (y - T • axis p) v.1.2.1.1 - Real.cos p.beta * T| ≤
      (1 + εv p ^ 2) * (D + 2 * (εv p * Gv p v * (2 * S + T))) / (Real.sqrt (p.b : ℝ)) + T * εv p ^ 2 := by
  intro y T S D
  have hΔ := Δ_ge p v hlt
  have hd1 : |sign sg * p.delta| = p.delta := abs_sign_delta p v hlt sg x hx
  obtain ⟨-, -, -, hδ0⟩ := D_facts p
  have ht := t_ge' p
  have hd2 : |-(p.t : ℝ) * p.delta| = p.t * p.delta := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg hδ0]
  obtain ⟨c1, c2, c3, c4, c5⟩ := gen_C p v hlt y (sign sg * p.delta) (-(p.t : ℝ) * p.delta)
    T (by simp only [T]; linarith) (key_gensys p v hlt sg x hx)
  simp only [hd1, hd2] at c1 c2 c3 c4 c5
  refine ⟨c1, ?_, c3, c4, c5⟩
  have : 3 * κv p * (2 * S + T) = 3 * (κv p * (2 * S + T)) := by ring
  linarith

theorem core_num :
    |ζ p (x - origin p v.1.1.1.1) - 4 * Δv p v / 2| ≤ 1 / 5 * (1 / p.N) ∧
    |Qq p (x - origin p v.1.1.1.1) v.1.1.1.1| ≤ 1 / 50 ∧
    |Qq p (x - origin p v.1.1.1.1 - (4 * Δv p v) • axis p) v.1.2.1.1| ≤ 22 / 5 * Δv p v ∧
    Hsv p v * |Qq p (x - origin p v.1.1.1.1) v.1.1.1.1 - Qq p (x - origin p v.1.1.1.1 - (4 * Δv p v) • axis p) v.1.2.1.1 -
      Real.cos p.beta * (4 * Δv p v)| ≤ 1 / 10 := by
  have hc := core_raw p v hlt sg x hx
  dsimp only at hc
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  set S := |Qq p (x - origin p v.1.1.1.1) v.1.1.1.1| + |Qq p (x - origin p v.1.1.1.1 - (4 * Δv p v) • axis p) v.1.2.1.1| +
    |ζ p (x - origin p v.1.1.1.1) - 4 * Δv p v / 2| with hS
  set D := p.delta + p.t * p.delta with hDdef
  have hΔ := Δ_ge p v hlt
  obtain ⟨hD1, hD2, hδ, hδ0⟩ := D_facts p
  have hD : D = (1 + (p.t : ℝ)) * p.delta := by rw [hDdef]; ring
  rw [← hD] at hD1 hD2
  have hN := N_pos p
  have hN0 : (0 : ℝ) < p.N := by linarith
  set n := 1 / (p.N : ℝ) with hn
  have hn6 : n ≤ 1 / 6 := by rw [hn, div_le_div_iff₀ hN0 (by norm_num)]; linarith
  have hn0 : 0 ≤ n := by positivity
  have hsb1 : 1 ≤ (Real.sqrt (p.b : ℝ)) := by rw [Real.one_le_sqrt]; exact b_ge' p
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := smalls p v hlt
  have hε0 := eps_nonneg p
  have hκ0 : 0 ≤ κv p := hε0.trans k1
  have hε2 : εv p ^ 2 ≤ 1 / 10 ^ 8 := by
    have : εv p ≤ 1 / 10 ^ 4 := k1.trans k2
    calc εv p ^ 2 ≤ (1 / 10 ^ 4) ^ 2 := pow_le_pow_left₀ hε0 this 2
      _ = 1 / 10 ^ 8 := by norm_num
  have hD0 : 0 ≤ D := by rw [hD]; have := t_ge' p; positivity
  have hX0 : 0 ≤ p.r * Hsv p v := mul_nonneg (alpha_spec p).2.2.2.2.2.le (Hs_pos p v hlt).le
  have ha4 : 0 ≤ (p.a : ℝ) ^ 4 := by positivity
  have e20 : 1 / (20 * (p.N : ℝ)) = 1 / 20 * n := by rw [hn]; field_simp
  have e1000 : 1 / (1000 * (p.N : ℝ)) = 1 / 1000 * n := by rw [hn]; field_simp
  rw [e20] at hD2; rw [e1000] at hδ
  have hrD : p.r * Hsv p v * D ≤ 101 / 500 * n := by
    have h1 : p.r * Hsv p v ≤ 101 / 25 * (p.a : ℝ) ^ 4 :=
      (rHs_le p v hlt).trans (div_le_self (by positivity) hΔ)
    have := mul_le_mul_of_nonneg_right h1 hD0
    have e : 101 / 25 * (p.a : ℝ) ^ 4 * D = 101 / 25 * ((p.a : ℝ) ^ 4 * D) := by ring
    linarith
  have hS13 := nS c1 rfl hrD hD1 hn6 hΔ
  have hW30 : 2 * S + 4 * Δv p v ≤ 30 * Δv p v := by linarith
  have hκΔ : κv p * Δv p v ≤ 1 / 1000 * n := by rw [← e1000]; exact κΔ p v hlt
  have hκW := nκW hκΔ hW30 hκ0
  have hW0 : 0 ≤ 2 * S + 4 * Δv p v := by have : 0 ≤ S := by positivity
                                          linarith
  refine ⟨nω c2 hrD hε2 hΔ hsb1 (mul_nonneg hX0 hD0) hκW, nq1 c3 hδ hκW hn6, ?_, ?_⟩
  · have htd : (p.t : ℝ) * p.delta ≤ n := by rw [hDdef] at hD1; linarith
    exact nq2 c4 rfl hε2 htd hκW hn6 hΔ
  · have hHs0 := (Hs_pos p v hlt).le
    have hsb0 := sqrtb_pos p
    have hG0 := G_pos p v hlt
    have m1 := mul_le_mul_of_nonneg_left c5 hHs0
    have e : Hsv p v * ((1 + εv p ^ 2) * (D + 2 * (εv p * Gv p v * (2 * S + 4 * Δv p v))) / (Real.sqrt (p.b : ℝ)) +
        4 * Δv p v * εv p ^ 2) =
        (1 + εv p ^ 2) * ((Hsv p v / (Real.sqrt (p.b : ℝ))) * D + 2 * ((Hsv p v / (Real.sqrt (p.b : ℝ))) * (εv p * Gv p v) * (2 * S + 4 * Δv p v))) +
          (Hsv p v * εv p ^ 2) * (4 * Δv p v) := by field_simp
    rw [e] at m1
    have hHsb := Hs_sb p v hlt
    have f1 : (Hsv p v / (Real.sqrt (p.b : ℝ))) * D ≤ 1 / 5 * n := by
      have := mul_le_mul_of_nonneg_right hHsb hD0
      have e : 4 * (p.a : ℝ) ^ 4 * D = 4 * ((p.a : ℝ) ^ 4 * D) := by ring
      linarith
    have f2 : (Hsv p v / (Real.sqrt (p.b : ℝ))) * (εv p * Gv p v) ≤ 4 * κv p := by
      have := mul_le_mul_of_nonneg_right hHsb (mul_nonneg hε0 hG0)
      have e : 4 * (p.a : ℝ) ^ 4 * (εv p * Gv p v) = 4 * ((p.a : ℝ) ^ 4 * (εv p * Gv p v)) := by ring
      linarith
    have f3 : (Hsv p v * εv p ^ 2) * (4 * Δv p v) ≤ κv p * (4 * Δv p v) :=
      mul_le_mul_of_nonneg_right k7 (by linarith)
    have f4 : κv p * (4 * Δv p v) ≤ 4 / 1000 * n := by
      have e : κv p * (4 * Δv p v) = 4 * (κv p * Δv p v) := by ring
      linarith
    have hA0 : 0 ≤ (Hsv p v / (Real.sqrt (p.b : ℝ))) * D + 2 * ((Hsv p v / (Real.sqrt (p.b : ℝ))) * (εv p * Gv p v) * (2 * S + 4 * Δv p v)) := by
      have : 0 ≤ Hsv p v / (Real.sqrt (p.b : ℝ)) := by positivity
      have : 0 ≤ εv p * Gv p v := mul_nonneg hε0 hG0
      positivity
    exact nd m1 hε2 f1 f2 hκW f3 f4 hn6 hW0 hA0

end keynum
end KMeansL17


namespace KMeansL17
variable (p : Parameters)
section uniq
variable (v : Candidate p) (hlt : v.1.1.1.1 < v.1.2.1.1)
include hlt

lemma key_eqs (sg : Bool) : KeyEquations p v sg (key p v sg) := by
  unfold key; rw [if_neg (i_ne p v hlt)]
  exact Classical.epsilon_spec (key_exists p v hlt sg)

noncomputable def tgt (sg : Bool) : (Fin p.b → ℝ) × (Fin p.b → ℝ) × ℝ :=
  (fun j => if j = v.1.1.1.2 then sign sg * p.delta + inner ℝ (origin p v.1.1.1.1) (ρ1 p v)
      else inner ℝ (origin p v.1.1.1.1) (localEP p v.1.1.1.1 j),
   fun j => if j = v.1.2.1.2 then (-(p.t : ℝ) * p.delta -
        4 * ((v.1.2.1.1.val : ℝ) - v.1.1.1.1.val) * Real.sqrt p.b * Real.cos p.beta) +
        inner ℝ (origin p v.1.2.1.1) (ρ2 p v)
      else inner ℝ (origin p v.1.2.1.1) (localEP p v.1.2.1.1 j),
   (‖designated p v (targetStates p v) true‖ ^ 2 - ‖designated p v (targetStates p v) false‖ ^ 2) / 2)

lemma Φ_tgt (sg : Bool) (x : E p.d) (hx : KeyEquations p v sg x) : Φ p v x = tgt p v sg := by
  dsimp only [KeyEquations] at hx
  obtain ⟨k1, k2, k3, k4⟩ := hx
  have hne := i_ne p v hlt
  rw [Φ_apply]; unfold tgt
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) ?_)
  · by_cases hj : j = v.1.1.1.2
    · simp only [if_pos hj]; unfold ρ1; rw [inner_sub_left] at k1; linarith
    · simp only [if_neg hj]
      have := k3 v.1.1.1.1 j (Or.inl rfl) (fun e => hj (by rw [Prod.ext_iff] at e; exact e.2))
        (fun e => hne (by rw [Prod.ext_iff] at e; exact e.1))
      rw [inner_sub_left] at this; linarith
  · by_cases hj : j = v.1.2.1.2
    · simp only [if_pos hj]; unfold ρ2; rw [inner_sub_left] at k2; linarith
    · simp only [if_neg hj]
      have := k3 v.1.2.1.1 j (Or.inr rfl) (fun e => hne (by rw [Prod.ext_iff] at e; exact e.1.symm))
        (fun e => hj (by rw [Prod.ext_iff] at e; exact e.2))
      rw [inner_sub_left] at this; linarith
  · show inner ℝ x (zv p v) = _
    rw [← zv_eq p v hlt, inner_sub_right]
    rw [norm_sub_sq_real, norm_sub_sq_real] at k4
    linarith

lemma key_unique (sg : Bool) (x : E p.d) (hx : KeyEquations p v sg x) : x = key p v sg :=
  Φ_injective p v hlt ((Φ_tgt p v hlt sg x hx).trans (Φ_tgt p v hlt sg _ (key_eqs p v hlt sg)).symm)

end uniq
end KMeansL17


theorem solution (p : Parameters) (v : Candidate p) (hlt : v.1.1.1.1 < v.1.2.1.1) :
    (∀ sg, KeyEquations p v sg (key p v sg)) ∧
    (∀ sg x, KeyEquations p v sg x → x = key p v sg) ∧
    (∀ sg x, KeyEquations p v sg x →
      let Δ : ℝ := (v.1.2.1.1.val : ℝ) - v.1.1.1.1.val
      let Hs : ℝ := 1 / ((Real.sin (p.theta v.1.2.1.1) * Real.cos (p.theta v.1.1.1.1) -
        Real.cos (p.theta v.1.2.1.1) * Real.sin (p.theta v.1.1.1.1)) * Real.sin p.beta)
      let q₁ : ℝ := inner ℝ (x - origin p v.1.1.1.1) (localBarP p v.1.1.1.1)
      let q₂ : ℝ := inner ℝ (x - origin p v.1.2.1.1) (localBarP p v.1.2.1.1)
      |inner ℝ (x - origin p v.1.1.1.1) (axis p) - 2 * Δ| ≤ 1 / 5 * (1 / (p.N : ℝ)) ∧
      |q₁| ≤ 1 / 50 ∧ |q₂| ≤ 22 / 5 * Δ ∧
      Hs * |q₁ - q₂ - Real.cos p.beta * (4 * Δ)| ≤ 1 / 10) := by
  refine ⟨fun sg => KMeansL17.key_eqs p v hlt sg, fun sg x hx => KMeansL17.key_unique p v hlt sg x hx,
    fun sg x hx => ?_⟩
  intro Δ Hs q₁ q₂
  obtain ⟨h1, h2, h3, h4⟩ := KMeansL17.core_num p v hlt sg x hx
  have hw : x - origin p v.1.1.1.1 - (4 * KMeansL17.Δv p v) • axis p = x - origin p v.1.2.1.1 := by
    rw [KMeansL17.O2_eq p v hlt, sub_sub]
  simp only [hw, KMeansL17.Qq_eq] at h2 h3 h4
  have e : KMeansL17.ζ p (x - origin p v.1.1.1.1) - 4 * KMeansL17.Δv p v / 2 =
      inner ℝ (x - origin p v.1.1.1.1) (axis p) - 2 * Δ := by
    unfold KMeansL17.ζ KMeansL17.Δv; ring
  rw [e] at h1
  exact ⟨h1, h2, h3, h4⟩

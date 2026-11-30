-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1321_b1
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T20:43:36.079993+00:00
-- url     : https://prove2.me/submissions/f39d7152-0f6b-462f-a6a5-9a216f2ef033

import Theorems.hex_2f.hex_cb.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_majorant
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Theorems.hex_bc.hex_c2.Thm_HlawkaSchatten_DiagonalCutoff6_signed_majorant
/- Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa,
bwdaugherty and Yuxuan Xu. All new numerical implications are checked below. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalConstruction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- The coordinate `p`-norm is nonnegative. -/
theorem lpNorm_nonneg (p : ℝ) (x : ι → E) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- The coordinate `p`-norm agrees with the `PiLp` norm. -/
theorem lpNorm_eq_piLp {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  rw [PiLp.norm_eq_sum (by simpa only [ENNReal.toReal_ofReal hp.le] using hp)]
  simp [lpNorm, ENNReal.toReal_ofReal hp.le]

/-- The `p`-norm of zero is zero. -/
@[simp]
theorem lpNorm_zero {p : ℝ} (hp : 0 < p) : lpNorm p (0 : ι → E) = 0 := by
  simp [lpNorm, hp.ne']

/-- The `p`-norm is invariant under negation. -/
@[simp]
theorem lpNorm_neg (p : ℝ) (x : ι → E) : lpNorm p (-x) = lpNorm p x := by
  simp [lpNorm]

/-- Minkowski's inequality for the coordinate `p`-norm. -/
theorem lpNorm_add {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa only [lpNorm_eq_piLp hp0, ← WithLp.toLp_add] using
    norm_add_le (WithLp.toLp (ENNReal.ofReal p) x) (WithLp.toLp (ENNReal.ofReal p) y)

/-- Each coordinate norm is at most the `p`-norm. -/
theorem norm_apply_le_lpNorm {p : ℝ} (hp : 1 ≤ p) (x : ι → E) (i : ι) :
    ‖x i‖ ≤ lpNorm p x := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [lpNorm_eq_piLp hp0]
  exact PiLp.norm_apply_le (WithLp.toLp (ENNReal.ofReal p) x) i

/-- Raising the `p`-norm to the `p`-th power recovers the sum of `p`-th powers. -/
theorem lpNorm_rpow {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x ^ p = ∑ i, ‖x i‖ ^ p := by
  unfold lpNorm
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  rw [one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The `p`-norm vanishes iff the vector is zero. -/
theorem lpNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hs : (∑ i, ‖x i‖ ^ p) = 0 := by
      rw [← lpNorm_rpow hp x, h, Real.zero_rpow hp.ne']
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)).mp hs
    funext i
    exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg (x i)) hp.ne').mp
      (hi i (Finset.mem_univ i)))
  · rintro rfl
    exact lpNorm_zero hp

/-- A nonzero vector has strictly positive `p`-norm. -/
theorem lpNorm_pos {p : ℝ} (hp : 0 < p) {x : ι → E} (hx : x ≠ 0) :
    0 < lpNorm p x :=
  lt_of_le_of_ne (lpNorm_nonneg p x) (Ne.symm ((lpNorm_eq_zero_iff hp x).not.mpr hx))

/-- The `p`-norm of a constant vector. -/
theorem lpNorm_const {p : ℝ} (hp : 0 < p) (x : E) :
    lpNorm p (fun _ : ι ↦ x) = (Fintype.card ι : ℝ) ^ (1 / p) * ‖x‖ := by
  unfold lpNorm
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The `p`-norm scales homogeneously. -/
theorem lpNorm_smul [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p)
    (c : ℝ) (x : ι → E) : lpNorm p (c • x) = |c| * lpNorm p x := by
  unfold lpNorm
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The coordinate `p`-norm is convex for `p ≥ 1`. -/
theorem convexOn_lpNorm [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (lpNorm p : (ι → E) → ℝ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  have hp0 := zero_lt_one.trans_le hp
  simpa only [lpNorm_smul hp0, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul]
    using lpNorm_add hp (a • x) (b • y)

/-- The coordinate `p`-norm is continuous. -/
theorem continuous_lpNorm {p : ℝ} (hp : 0 < p) :
    Continuous (lpNorm p : (ι → E) → ℝ) := by
  exact (continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).norm.rpow_const (fun _ ↦ Or.inr hp.le)).rpow_const
      (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- The `p`-norm is at most `n^(1/p) * M` when each coordinate norm is at most `M`. -/
theorem lpNorm_le_card_root_mul {p M : ℝ} (hp : 0 < p) (hM : 0 ≤ M)
    (x : ι → E) (hx : ∀ i, ‖x i‖ ≤ M) :
    lpNorm p x ≤ (Fintype.card ι : ℝ) ^ (1 / p) * M := by
  have hsum : (∑ i, ‖x i‖ ^ p) ≤ (Fintype.card ι : ℝ) * M ^ p := by
    calc
      _ ≤ ∑ _ : ι, M ^ p :=
        Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hx i) hp.le
      _ = _ := by simp
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hM _),
    ← Real.rpow_mul hM, mul_one_div_cancel hp.ne', Real.rpow_one] at h
  exact h

/-- The `p`-norm of real coordinates equals the `p`-norm of their complex embeddings. -/
theorem lpNorm_ofReal (p : ℝ) (x : ι → ℝ) :
    lpNorm p (fun i ↦ (x i : ℂ)) = lpNorm p x := by
  simp [lpNorm]

/-- Appending zero coordinates does not change the `p`-norm. -/
theorem lpNorm_fin_append_zero {p : ℝ} (hp : 0 < p) {n : ℕ}
    (x : Fin n → E) (m : ℕ) :
    lpNorm p (Fin.append x (0 : Fin m → E)) = lpNorm p x := by
  simp [lpNorm, Fin.sum_univ_add, hp.ne']

/-- A Hlawka constant in dimension `n` is also admissible in every lower dimension. -/
theorem hasHlawkaConstant_fin_of_le {p C : ℝ} (hp : 0 < p)
    {m n : ℕ} (hn : m ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin m → E) → ℝ) C := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  intro x y z
  have h := hC (Fin.append x (0 : Fin k → E))
    (Fin.append y (0 : Fin k → E)) (Fin.append z (0 : Fin k → E))
  have hadd (u v : Fin m → E) :
      Fin.append u (0 : Fin k → E) + Fin.append v (0 : Fin k → E) =
        Fin.append (u + v) (0 : Fin k → E) := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  simpa only [tripleGap, pairGapSum, pairGap, hadd, lpNorm_fin_append_zero hp] using h

/-- A Hlawka constant in dimension `n ≥ 3` is admissible in dimension 3. -/
theorem hasHlawkaConstant_fin_three_of_ge {p C : ℝ} (hp : 0 < p)
    {n : ℕ} (hn : 3 ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → E) → ℝ) C :=
  hasHlawkaConstant_fin_of_le hp hn hC

/-- The `p`-norm is invariant under coordinate permutation. -/
theorem lpNorm_comp_equiv {κ : Type*} [Fintype κ]
    (p : ℝ) (x : κ → E) (e : ι ≃ κ) : lpNorm p (x ∘ e) = lpNorm p x := by
  unfold lpNorm
  congr 1
  exact e.sum_comp (fun i ↦ ‖x i‖ ^ p)

/-- The `p`-norm restricted to a subtype equals the full norm when unsupported entries vanish. -/
theorem lpNorm_subtype {p : ℝ} (hp : 0 < p) (x : ι → E)
    (P : ι → Prop) [DecidablePred P] (hx : ∀ i, ¬P i → x i = 0) :
    lpNorm p (fun i : Subtype P ↦ x i.1) = lpNorm p x := by
  unfold lpNorm
  congr 1
  have hzero : (∑ i : {i : ι // ¬P i}, ‖x i.1‖ ^ p) = 0 := by
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hx i.1 i.2, hp.ne']
  rw [← Fintype.sum_subtype_add_sum_subtype P (fun i ↦ ‖x i‖ ^ p), hzero, add_zero]

/-- A Hlawka constant in dimension 3 lifts to any index type of cardinality at most 3. -/
theorem hasHlawkaConstant_of_card_le_three {p C : ℝ} (hp : 0 < p)
    (hcard : Fintype.card ι ≤ 3)
    (hC : HasHlawkaConstant (lpNorm p : (Fin 3 → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (ι → E) → ℝ) C := by
  let e := (Fintype.equivFin ι).symm
  have hf := hasHlawkaConstant_fin_of_le hp hcard hC
  intro x y z
  have h := hf (x ∘ e) (y ∘ e) (z ∘ e)
  have hadd (u v : ι → E) : u ∘ e + v ∘ e = (u + v) ∘ e := rfl
  simpa only [tripleGap, pairGapSum, pairGap, hadd, lpNorm_comp_equiv] using h

/-- The pair deficit is nonneg for `p ≥ 1` by Minkowski. -/
theorem pairGap_nonneg {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    0 ≤ pairGap (lpNorm p) x y := sub_nonneg.mpr (lpNorm_add hp x y)

/-- The sum of pair deficits is nonneg for `p ≥ 1`. -/
theorem pairGapSum_nonneg {p : ℝ} (hp : 1 ≤ p) (x y z : ι → E) :
    0 ≤ pairGapSum (lpNorm p) x y z :=
  add_nonneg (add_nonneg (pairGap_nonneg hp x y) (pairGap_nonneg hp x z))
    (pairGap_nonneg hp y z)

end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalRealBundle
theorem sum3 (f : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ l, f l = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring
theorem lpNorm_eq3 (p : ℝ) (x : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : lpNorm p x = (|x i| ^ p + |x j| ^ p + |x k| ^ p) ^ (1/p) := by
  unfold lpNorm
  rw [sum3 (fun l ↦ ‖x l‖ ^ p) hij hik hjk]
  simp [Real.norm_eq_abs]
end HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalRealBundle
theorem le_rpow_of_pow_le {x X : ℝ} (hx : 0 ≤ x) (m k : ℕ) (hk : 0 < k)
    (h : X ^ k ≤ x ^ m) : X ≤ x ^ ((m : ℝ) / k) := by
  rcases le_or_gt X 0 with hX | hX
  · exact hX.trans (Real.rpow_nonneg hx _)
  · have e : x ^ ((m : ℝ) / k) = (x ^ m) ^ ((k : ℝ)⁻¹) := by
      rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
    rw [e]
    calc X = (X ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hX.le hk.ne').symm
      _ ≤ (x ^ m) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
theorem rpow_le_of_pow_le {x X : ℝ} (hx : 0 ≤ x) (hX : 0 ≤ X) (m k : ℕ) (hk : 0 < k)
    (h : x ^ m ≤ X ^ k) : x ^ ((m : ℝ) / k) ≤ X := by
  have e : x ^ ((m : ℝ) / k) = (x ^ m) ^ ((k : ℝ)⁻¹) := by
    rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
  rw [e]
  calc (x ^ m) ^ ((k : ℝ)⁻¹) ≤ (X ^ k) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = X := Real.pow_rpow_inv_natCast hX hk.ne'
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff12
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators

theorem norm_support {ι : Type*} [Fintype ι] {p q : ℝ}
    (hpq : p.HolderConjugate q) (w x : ι → ℝ)
    (hw : (∑ i, |w i| ^ q) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  have h := Real.inner_le_Lp_mul_Lq Finset.univ w x hpq.symm
  have hq : 0 ≤ 1/q := hpq.symm.one_div_nonneg
  have hr := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg (w i)) q) hw hq
  rw [Real.one_rpow] at hr
  have hn := lpNorm_nonneg p x
  have hm := mul_le_mul_of_nonneg_right hr hn
  simpa only [lpNorm, Real.norm_eq_abs, one_mul] using h.trans hm

theorem power12over11_upper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^12 ≤ y^11) : x^(12/11 : ℝ) ≤ y := by
  have hr := Real.rpow_le_rpow (pow_nonneg hx 12) h (by norm_num : (0 : ℝ) ≤ 1/11)
  rw [← Real.rpow_natCast x 12, ← Real.rpow_natCast y 11,
    ← Real.rpow_mul hx, ← Real.rpow_mul hy] at hr
  norm_num at hr ⊢
  exact hr

theorem norm_support12 (w v x : Fin 3 → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hp : ∀ i, |w i|^12 ≤ (v i)^11)
    (hs : (∑ i, v i) ≤ 1) : (∑ i, w i*x i) ≤ lpNorm 12 x := by
  apply norm_support (q := 12/11)
    (Real.holderConjugate_iff.mpr (by norm_num))
  exact (Finset.sum_le_sum fun i _ => power12over11_upper (abs_nonneg _) (hv i) (hp i)).trans hs

theorem power_ratio_upper {x y : ℝ} (m n : ℕ) (hn : 0 < n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^m ≤ y^n) :
    x^((m : ℝ)/(n : ℝ)) ≤ y := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr := Real.rpow_le_rpow (pow_nonneg hx m) h (one_div_nonneg.mpr hn0.le)
  rw [← Real.rpow_natCast x m, ← Real.rpow_natCast y n,
    ← Real.rpow_mul hx, ← Real.rpow_mul hy,
    mul_one_div_cancel hn0.ne', Real.rpow_one] at hr
  simpa only [div_eq_mul_inv, one_div, one_mul] using hr

theorem norm_support_interval {p b : ℝ} (hp : 1 < p) (hb : 1 < b)
    (hpb : p ≤ b) (w x : Fin 3 → ℝ)
    (hw1 : ∀ i, |w i| ≤ 1)
    (hw : (∑ i, |w i|^(b/(b-1))) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  have hqp : b/(b-1) ≤ p/(p-1) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have hq0 : 0 ≤ b/(b-1) := div_nonneg (by linarith) (by linarith)
  apply norm_support (q := p/(p-1))
    ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl)
  apply le_trans _ hw
  exact Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge'
    (abs_nonneg _) (hw1 i) hq0 hqp

theorem norm_support_interval_cert {p b : ℝ} (m n : ℕ) (hn : 0 < n)
    (hp : 1 < p) (hb : 1 < b) (hpb : p ≤ b)
    (hconj : b/(b-1) = (m : ℝ)/(n : ℝ))
    (w v x : Fin 3 → ℝ) (hw1 : ∀ i, |w i| ≤ 1) (hv : ∀ i, 0 ≤ v i)
    (hpowers : ∀ i, |w i|^m ≤ (v i)^n) (hs : (∑ i, v i) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  apply norm_support_interval hp hb hpb w x hw1
  rw [hconj]
  exact (Finset.sum_le_sum fun i _ =>
    power_ratio_upper m n hn (abs_nonneg _) (hv i) (hpowers i)).trans hs

end HlawkaSchatten.DiagonalCutoff12


set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6




theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]
theorem pair0 (X : Fin 3 → Fin 3 → ℝ) : pair X 0 = X 1+X 2 := by
  rw [pair,total_eq];abel
theorem pair1 (X : Fin 3 → Fin 3 → ℝ) : pair X 1 = X 0+X 2 := by
  rw [pair,total_eq];abel
theorem pair2 (X : Fin 3 → Fin 3 → ℝ) : pair X 2 = X 0+X 1 := by
  rw [pair,total_eq];abel


theorem oriented_frame {p q k d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (h : RelativeOrientedData p q k d X) : Frame p k (3*q) d X := by
  constructor
  · simpa [Fin.sum_univ_three] using h.sum
  · simpa [total_eq] using h.norm_le_total
  · simpa [total_eq] using h.total_one
  · simpa [total_eq] using h.total_cap.le
  · intro i;fin_cases i
    · simpa [pair0] using h.main0
    · simpa [pair1] using h.main1
    · simpa [pair2] using h.main2
  · intro i h';fin_cases i
    · simpa [pair0] using h.max0 h'
    · simpa [pair1] using h.max1 h'
    · simpa [pair2] using h.max2 h'
  · simpa [total_eq,Fin.sum_univ_three,pair0,pair1,pair2] using h.linear_failure

theorem total_relabel (e : Equiv.Perm (Fin 3)) (X : Fin 3 → Fin 3 → ℝ) :
    total (relabel e X) = total X ∘ e := by
  ext h
  simp only [total,Finset.sum_apply,relabel,Function.comp_apply]
  exact Equiv.sum_comp e (fun j => X j (e h))

theorem pair_relabel (e : Equiv.Perm (Fin 3)) (X : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    pair (relabel e X) i = pair X (e i) ∘ e := by
  ext h
  simp [pair,total_relabel,relabel]

theorem frame_relabel {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (h : Frame p k A d X) (e : Equiv.Perm (Fin 3)) : Frame p k A d (relabel e X) := by
  have hr (j : Fin 3) : lpNorm p (relabel e X j) = lpNorm p (X (e j)) :=
    lpNorm_comp_equiv p (X (e j)) e
  have ht : lpNorm p (total (relabel e X)) = lpNorm p (total X) := by
    rw [total_relabel,lpNorm_comp_equiv]
  have hp (i : Fin 3) : lpNorm p (pair (relabel e X) i) = lpNorm p (pair X (e i)) := by
    rw [pair_relabel,lpNorm_comp_equiv]
  constructor
  · simp_rw [hr];rw [Equiv.sum_comp e (fun j => lpNorm p (X j))];exact h.sum
  · intro j;rw [hr,ht];exact h.row_total (e j)
  · rw [ht];exact h.total_one
  · rw [ht];exact h.total_cap
  · intro i;rw [hp,pair_relabel];exact h.main (e i)
  · intro i j;rw [pair_relabel];exact h.maximal (e i) (e j)
  · simp_rw [ht,hp];rw [Equiv.sum_comp e (fun i => lpNorm p (pair X i))];exact h.linear_failure

theorem frame_box_of_base {p k A d ell u v w rho : ℝ}
    (base : ∀ X : Fin 3 → Fin 3 → ℝ, Frame p k A d X →
      (∀ i h, i ≠ h → 0 ≤ pair X i h) →
      (∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) →
      -u ≤ X 0 0 ∧ X 0 0 ≤ -ell ∧ v ≤ X 0 1 ∧ X 0 1 ≤ w)
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p k A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) :
    ∀ j i, if j=i then -u ≤ X j i ∧ X j i ≤ -ell else v ≤ X j i ∧ X j i ≤ w := by
  have permuted (e : Equiv.Perm (Fin 3)) :
      -u ≤ X (e 0) (e 0) ∧ X (e 0) (e 0) ≤ -ell ∧
      v ≤ X (e 0) (e 1) ∧ X (e 0) (e 1) ≤ w := by
    apply base (relabel e X) (frame_relabel hX e)
    · intro i j hij
      rw [pair_relabel]
      exact hsign (e i) (e j) (e.injective.ne hij)
    · intro i j hij
      rw [pair_relabel]
      exact hratio (e i) (e j) (e.injective.ne hij)
  have h0 := permuted (Equiv.refl (Fin 3))
  have h01 := permuted (Equiv.swap (0 : Fin 3) 1)
  have h02 := permuted (Equiv.swap (0 : Fin 3) 2)
  have h12 := permuted (Equiv.swap (1 : Fin 3) 2)
  have h120 := permuted ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1))
  have h201 := permuted ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2))
  norm_num [Equiv.swap_apply_def] at h0 h01 h02 h12 h120 h201
  intro j i
  fin_cases j <;> fin_cases i <;> simp only [ite_true,ite_false]
  · exact ⟨h0.1,h0.2.1⟩
  · exact h0.2.2
  · exact h12.2.2
  · exact h01.2.2
  · exact ⟨h01.1,h01.2.1⟩
  · exact h120.2.2
  · exact h201.2.2
  · exact h02.2.2
  · exact ⟨h02.1,h02.2.1⟩

theorem frame_ratio_of_base {p k A d rho R : ℝ}
    (base : ∀ X : Fin 3 → Fin 3 → ℝ, Frame p k A d X →
      (∀ i h, i ≠ h → 0 ≤ pair X i h) →
      (∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) →
      pair X 0 1 ≤ R*pair X 0 0)
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p k A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ R*pair X i i := by
  have permuted (e : Equiv.Perm (Fin 3)) :
      pair X (e 0) (e 1) ≤ R*pair X (e 0) (e 0) := by
    have hh := base (relabel e X) (frame_relabel hX e)
      (fun i j hij => by rw [pair_relabel];exact hsign (e i) (e j) (e.injective.ne hij))
      (fun i j hij => by rw [pair_relabel];exact hratio (e i) (e j) (e.injective.ne hij))
    simpa only [pair_relabel,Function.comp_apply] using hh
  have h0 := permuted (Equiv.refl (Fin 3))
  have h01 := permuted (Equiv.swap (0 : Fin 3) 1)
  have h02 := permuted (Equiv.swap (0 : Fin 3) 2)
  have h12 := permuted (Equiv.swap (1 : Fin 3) 2)
  have h120 := permuted ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1))
  have h201 := permuted ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2))
  norm_num [Equiv.swap_apply_def] at h0 h01 h02 h12 h120 h201
  intro i j hij
  rw [abs_of_nonneg (hsign i j hij)]
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals first | exact h0 | exact h01 | exact h02 | exact h12 | exact h120 | exact h201

end HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6


theorem pair_eq_of_distinct (X : Fin 3 → Fin 3 → ℝ) (i j l : Fin 3)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : pair X i = X j+X l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
  all_goals first
    | exact pair0 X
    | exact (pair0 X).trans (add_comm _ _)
    | exact pair1 X
    | exact (pair1 X).trans (add_comm _ _)
    | exact pair2 X
    | exact (pair2 X).trans (add_comm _ _)

theorem frame_linear_data {p k A d : ℝ} (hp : 1 ≤ p) (X : Fin 3 → Fin 3 → ℝ)
    (h : Frame p k A d X) :
    LinearData k A d X (fun j => lpNorm p (X j))
      (fun i => lpNorm p (pair X i)) (lpNorm p (total X)) := by
  have hn (j : Fin 3) := lpNorm_nonneg p (X j)
  have hs : lpNorm p (X 0)+lpNorm p (X 1)+lpNorm p (X 2)=3 := by
    simpa [Fin.sum_univ_three] using h.sum
  constructor
  · exact hs
  · exact hn
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap
  · intro j i;exact abs_le.mp (norm_apply_le_lpNorm hp (X j) i)
  · intro i;simpa [total_eq] using abs_le.mp (norm_apply_le_lpNorm hp (total X) i)
  · intro i;exact lpNorm_nonneg p (pair X i)
  · intro i;fin_cases i
    · change lpNorm p (pair X 0) ≤ 3-lpNorm p (X 0)
      rw [pair0];linarith only [lpNorm_add hp (X 1) (X 2),hs]
    · change lpNorm p (pair X 1) ≤ 3-lpNorm p (X 1)
      rw [pair1];linarith only [lpNorm_add hp (X 0) (X 2),hs]
    · change lpNorm p (pair X 2) ≤ 3-lpNorm p (X 2)
      rw [pair2];linarith only [lpNorm_add hp (X 0) (X 1),hs]
  · exact h.main
  · exact h.maximal
  · intro i
    have hh := lpNorm_add hp (total X) (-X i)
    simpa [pair,sub_eq_add_neg] using hh
  · intro i
    have hh := lpNorm_add hp (pair X i) (X i)
    simpa [pair] using hh
  · intro i j l hij hil hjl
    rw [pair_eq_of_distinct X i j l hij hil hjl]
    have hh := lpNorm_add hp (X j+X l) (-X l)
    have he : X j+X l+-X l = X j := by abel
    rw [he,lpNorm_neg] at hh
    linarith
  · simpa [Fin.sum_univ_three] using h.linear_failure

theorem linear_data_bounds {k A d T : ℝ} {X : Fin 3 → Fin 3 → ℝ} {N P : Fin 3 → ℝ}
    (h : LinearData k A d X N P T) (hA : A ≤ 3) :
    (∀ j i, -3 ≤ X j i ∧ X j i ≤ 3) ∧
    (∀ j, -3 ≤ N j ∧ N j ≤ 3) ∧ (∀ i, -3 ≤ P i ∧ P i ≤ 3) ∧ (-3 ≤ T ∧ T ≤ 3) := by
  have hN (j : Fin 3) : 0 ≤ N j ∧ N j ≤ 3 := by
    refine ⟨h.Nnonneg j,?_⟩
    exact ((h.Ntotal j).trans h.Tcap).trans hA
  refine ⟨?_,?_,?_,?_⟩
  · intro j i;have hc := h.coord j i;have hn := hN j;constructor <;> linarith
  · intro j;have hn := hN j;constructor <;> linarith
  · intro i;have hn := hN i;have ht := h.Ptriangle i
    have hz := h.Pnonneg i;constructor <;> linarith
  · constructor <;> linarith only [h.Tone,h.Tcap,hA]

theorem positive_pair_majorant {p a rho alpha : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (halpha : 0 ≤ alpha)
    (hc1 : 1+rho^a ≤ (1+alpha*rho)^a)
    (hc2 : 1+2*rho^a ≤ (1+2*alpha*rho)^a)
    (X : Fin 3 → Fin 3 → ℝ)
    (hm : ∀ i, 0 ≤ pair X i i)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i)
    (i j l : Fin 3) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    lpNorm p (pair X i) ≤ pair X i i+alpha*(pair X i j+pair X i l) := by
  rw [HlawkaSchatten.DiagonalRealBundle.lpNorm_eq3 p _ hij hil hjl]
  have hh := signed_majorant hp ha hap hrho hrho1 halpha hc1 hc2 (hm i)
    (hratio i j hij) (hratio i l hil)
  simpa only [abs_of_nonneg (hsign i j hij),abs_of_nonneg (hsign i l hil)] using hh

theorem frame_weaken {p k A d k' A' d' : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hp : 1 ≤ p) (h : Frame p k A d X) (hk : k' ≤ k) (hA : A ≤ A') (hd : d' ≤ d) :
    Frame p k' A' d' X := by
  have f := frame_linear_data hp X h
  have hs : (∑ i, lpNorm p (pair X i)) ≤ 6 := by
    rw [Fin.sum_univ_three]
    have hh := f.sum
    linarith only [f.Ptriangle 0,f.Ptriangle 1,f.Ptriangle 2,hh]
  constructor
  · exact h.sum
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap.trans hA
  · intro i
    exact (mul_le_mul_of_nonneg_right hd (lpNorm_nonneg p (pair X i))).trans (h.main i)
  · exact h.maximal
  · have hh := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hs)
    linarith only [hh,h.linear_failure]

end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem frame_box_of_interval_base {p k A d ell u v w rho lo : ℝ}
    (base : ∀ X : Fin 3 → Fin 3 → ℝ, Frame p k A d X →
      (∀ i h, i ≠ h → 0 ≤ pair X i h) →
      (∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) →
      (∀ i h, i ≠ h → lo*pair X i i ≤ pair X i h) →
      -u ≤ X 0 0 ∧ X 0 0 ≤ -ell ∧ v ≤ X 0 1 ∧ X 0 1 ≤ w)
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p k A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i)
    (hlower : ∀ i h, i ≠ h → lo*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -u ≤ X j i ∧ X j i ≤ -ell else v ≤ X j i ∧ X j i ≤ w := by
  have permuted (e : Equiv.Perm (Fin 3)) :
      -u ≤ X (e 0) (e 0) ∧ X (e 0) (e 0) ≤ -ell ∧
      v ≤ X (e 0) (e 1) ∧ X (e 0) (e 1) ≤ w := by
    apply base (relabel e X) (frame_relabel hX e)
    · intro i j hij
      rw [pair_relabel]
      exact hsign (e i) (e j) (e.injective.ne hij)
    · intro i j hij
      rw [pair_relabel]
      exact hratio (e i) (e j) (e.injective.ne hij)
    · intro i j hij
      rw [pair_relabel]
      exact hlower (e i) (e j) (e.injective.ne hij)
  have h0 := permuted (Equiv.refl (Fin 3))
  have h01 := permuted (Equiv.swap (0 : Fin 3) 1)
  have h02 := permuted (Equiv.swap (0 : Fin 3) 2)
  have h12 := permuted (Equiv.swap (1 : Fin 3) 2)
  have h120 := permuted ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1))
  have h201 := permuted ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2))
  norm_num [Equiv.swap_apply_def] at h0 h01 h02 h12 h120 h201
  intro j i
  fin_cases j <;> fin_cases i <;> simp only [ite_true,ite_false]
  · exact ⟨h0.1,h0.2.1⟩
  · exact h0.2.2
  · exact h12.2.2
  · exact h01.2.2
  · exact ⟨h01.1,h01.2.1⟩
  · exact h120.2.2
  · exact h201.2.2
  · exact h02.2.2
  · exact ⟨h02.1,h02.2.1⟩

theorem frame_interval_of_base {p k A d rho lo R L : ℝ}
    (base : ∀ X : Fin 3 → Fin 3 → ℝ, Frame p k A d X →
      (∀ i h, i ≠ h → 0 ≤ pair X i h) →
      (∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) →
      (∀ i h, i ≠ h → lo*pair X i i ≤ pair X i h) →
      L*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ R*pair X 0 0)
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p k A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i)
    (hlower : ∀ i h, i ≠ h → lo*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → L*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ R*pair X i i := by
  have permuted (e : Equiv.Perm (Fin 3)) :
      L*pair X (e 0) (e 0) ≤ pair X (e 0) (e 1) ∧
        pair X (e 0) (e 1) ≤ R*pair X (e 0) (e 0) := by
    have hh := base (relabel e X) (frame_relabel hX e)
      (fun i j hij => by rw [pair_relabel];exact hsign (e i) (e j) (e.injective.ne hij))
      (fun i j hij => by rw [pair_relabel];exact hratio (e i) (e j) (e.injective.ne hij))
      (fun i j hij => by rw [pair_relabel];exact hlower (e i) (e j) (e.injective.ne hij))
    simpa only [pair_relabel,Function.comp_apply] using hh
  have h0 := permuted (Equiv.refl (Fin 3))
  have h01 := permuted (Equiv.swap (0 : Fin 3) 1)
  have h02 := permuted (Equiv.swap (0 : Fin 3) 2)
  have h12 := permuted (Equiv.swap (1 : Fin 3) 2)
  have h120 := permuted ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1))
  have h201 := permuted ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2))
  norm_num [Equiv.swap_apply_def] at h0 h01 h02 h12 h120 h201
  intro i j hij
  rw [abs_of_nonneg (hsign i j hij)]
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals first | exact h0 | exact h01 | exact h02 | exact h12 | exact h120 | exact h201


theorem rectangle_pair_majorant {p a lo hi c alpha : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hlo : 0 ≤ lo) (hlohi : lo < hi) (hhi : hi ≤ 1) (halpha : 0 ≤ alpha)
    (hc : 1 ≤ c+2*alpha*lo)
    (hcorner00 : 1+2*lo^a ≤ (c+2*alpha*lo)^a)
    (hcorner10 : 1+hi^a+lo^a ≤ (c+alpha*(hi+lo))^a)
    (hcorner11 : 1+2*hi^a ≤ (c+2*alpha*hi)^a)
    (X : Fin 3 → Fin 3 → ℝ)
    (hmain : ∀ i, 0 ≤ pair X i i)
    (hlower : ∀ i h, i ≠ h → lo*pair X i i ≤ pair X i h)
    (hupper : ∀ i h, i ≠ h → |pair X i h| ≤ hi*pair X i i)
    (i j l : Fin 3) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    lpNorm p (pair X i) ≤ c*pair X i i+alpha*(pair X i j+pair X i l) := by
  have hh := rectangle_majorant hp ha hap hlo hlohi hhi halpha hc hcorner00 hcorner10 hcorner11
    (hmain i) (hlower i j hij) ((le_abs_self _).trans (hupper i j hij))
    (hlower i l hil) ((le_abs_self _).trans (hupper i l hil))
  have he : lpNorm p (pair X i) =
      (|pair X i i|^p+|pair X i j|^p+|pair X i l|^p)^(1/p) := by
    simp only [lpNorm,Real.norm_eq_abs]
    congr 1
    fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
    all_goals simp [Fin.sum_univ_three] <;> ring
  rw [he]
  exact hh

end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff4

theorem rational_powers_le (a b c d m n : ℕ) (hb : 0 < b) (hd : 0 < d)
    (h : a^m*d^n ≤ c^n*b^m) :
    ((a : ℝ)/b)^m ≤ ((c : ℝ)/d)^n := by
  rw [div_pow,div_pow]
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  apply (div_le_div_iff₀ (pow_pos hb' m) (pow_pos hd' n)).mpr
  exact_mod_cast h

theorem rectangle_budgets {a lo hi c alpha pl ph : ℝ}
    (hl : lo^a ≤ pl) (hh : hi^a ≤ ph)
    (h00 : 1+2*pl ≤ (c+2*alpha*lo)^a)
    (h10 : 1+ph+pl ≤ (c+alpha*(hi+lo))^a)
    (h11 : 1+2*ph ≤ (c+2*alpha*hi)^a) :
    1+2*lo^a ≤ (c+2*alpha*lo)^a ∧
    1+hi^a+lo^a ≤ (c+alpha*(hi+lo))^a ∧
    1+2*hi^a ≤ (c+2*alpha*hi)^a := by
  constructor
  · linarith only [hl,h00]
  constructor
  · linarith only [hl,hh,h10]
  · linarith only [hh,h11]

theorem sum_two_bounds {x y X Y z : ℝ} (hx : x ≤ X) (hy : y ≤ Y)
    (hz : X+2*Y ≤ z) : x+2*y ≤ z := by
  linarith only [hx,hy,hz]

theorem three_bounds {x X : ℝ} (hx : x ≤ X) (hX : 3*X ≤ 1) : x+x+x ≤ 1 := by
  linarith only [hx,hX]

end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1321_s3_0 (p : ℝ) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-1030131641/5000000000 : ℝ)*x 0 + (2714972301/5000000000 : ℝ)*x 1 + (2614545847/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1030131641/5000000000 : ℝ)^4281 ≤ (1253776701157/10000000000000 : ℝ)^3257 := by
    have hnat : (1030131641 : ℕ)^4281*10000000000000^3257 ≤ 1253776701157^3257*5000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1030131641 5000000000 1253776701157 10000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2714972301/5000000000 : ℝ)^4281 ≤ (22407073650839/50000000000000 : ℝ)^3257 := by
    have hnat : (2714972301 : ℕ)^4281*50000000000000^3257 ≤ 22407073650839^3257*5000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2714972301 5000000000 22407073650839 50000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2614545847/5000000000 : ℝ)^4281 ≤ (42648085668283/100000000000000 : ℝ)^3257 := by
    have hnat : (2614545847 : ℕ)^4281*100000000000000^3257 ≤ 42648085668283^3257*5000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2614545847 5000000000 42648085668283 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4281/1024 : ℝ)) 4281 3257 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1030131641/5000000000 : ℝ), (2714972301/5000000000 : ℝ), (2614545847/5000000000 : ℝ)] ![(1253776701157/10000000000000 : ℝ), (22407073650839/50000000000000 : ℝ), (42648085668283/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1030131641/5000000000 : ℝ)|^4281 ≤ (1253776701157/10000000000000 : ℝ)^3257
        have hw : |(-1030131641/5000000000 : ℝ)|=(1030131641/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2714972301/5000000000 : ℝ)|^4281 ≤ (22407073650839/50000000000000 : ℝ)^3257
        have hw : |(2714972301/5000000000 : ℝ)|=(2714972301/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2614545847/5000000000 : ℝ)|^4281 ≤ (42648085668283/100000000000000 : ℝ)^3257
        have hw : |(2614545847/5000000000 : ℝ)|=(2614545847/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1321_s3_1 (p : ℝ) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5353455493/10000000000 : ℝ)*x 0 + (-108148551/500000000 : ℝ)*x 1 + (2614545877/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5353455493/10000000000 : ℝ)^4281 ≤ (8797248302449/20000000000000 : ℝ)^3257 := by
    have hnat : (5353455493 : ℕ)^4281*20000000000000^3257 ≤ 8797248302449^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5353455493 10000000000 8797248302449 20000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (108148551/500000000 : ℝ)^4281 ≤ (2673134432013/20000000000000 : ℝ)^3257 := by
    have hnat : (108148551 : ℕ)^4281*20000000000000^3257 ≤ 2673134432013^3257*500000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      108148551 500000000 2673134432013 20000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2614545877/5000000000 : ℝ)^4281 ≤ (10662021577873/25000000000000 : ℝ)^3257 := by
    have hnat : (2614545877 : ℕ)^4281*25000000000000^3257 ≤ 10662021577873^3257*5000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2614545877 5000000000 10662021577873 25000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4281/1024 : ℝ)) 4281 3257 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5353455493/10000000000 : ℝ), (-108148551/500000000 : ℝ), (2614545877/5000000000 : ℝ)] ![(8797248302449/20000000000000 : ℝ), (2673134432013/20000000000000 : ℝ), (10662021577873/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5353455493/10000000000 : ℝ)|^4281 ≤ (8797248302449/20000000000000 : ℝ)^3257
        have hw : |(5353455493/10000000000 : ℝ)|=(5353455493/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-108148551/500000000 : ℝ)|^4281 ≤ (2673134432013/20000000000000 : ℝ)^3257
        have hw : |(-108148551/500000000 : ℝ)|=(108148551/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2614545877/5000000000 : ℝ)|^4281 ≤ (10662021577873/25000000000000 : ℝ)^3257
        have hw : |(2614545877/5000000000 : ℝ)|=(2614545877/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1321_s3_2 (p : ℝ) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5353455333/10000000000 : ℝ)*x 0 + (209163683/400000000 : ℝ)*x 1 + (-216297081/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5353455333/10000000000 : ℝ)^4281 ≤ (439862397843/1000000000000 : ℝ)^3257 := by
    have hnat : (5353455333 : ℕ)^4281*1000000000000^3257 ≤ 439862397843^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5353455333 10000000000 439862397843 1000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (209163683/400000000 : ℝ)^4281 ≤ (42648089752659/100000000000000 : ℝ)^3257 := by
    have hnat : (209163683 : ℕ)^4281*100000000000000^3257 ≤ 42648089752659^3257*400000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      209163683 400000000 42648089752659 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (216297081/1000000000 : ℝ)^4281 ≤ (13365670454427/100000000000000 : ℝ)^3257 := by
    have hnat : (216297081 : ℕ)^4281*100000000000000^3257 ≤ 13365670454427^3257*1000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      216297081 1000000000 13365670454427 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4281/1024 : ℝ)) 4281 3257 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5353455333/10000000000 : ℝ), (209163683/400000000 : ℝ), (-216297081/1000000000 : ℝ)] ![(439862397843/1000000000000 : ℝ), (42648089752659/100000000000000 : ℝ), (13365670454427/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5353455333/10000000000 : ℝ)|^4281 ≤ (439862397843/1000000000000 : ℝ)^3257
        have hw : |(5353455333/10000000000 : ℝ)|=(5353455333/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(209163683/400000000 : ℝ)|^4281 ≤ (42648089752659/100000000000000 : ℝ)^3257
        have hw : |(209163683/400000000 : ℝ)|=(209163683/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-216297081/1000000000 : ℝ)|^4281 ≤ (13365670454427/100000000000000 : ℝ)^3257
        have hw : |(-216297081/1000000000 : ℝ)|=(216297081/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1321_s3_3 (p : ℝ) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (541367439/1250000000 : ℝ)*x 0 + (4126990849/10000000000 : ℝ)*x 1 + (4544369819/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (541367439/1250000000 : ℝ)^4281 ≤ (8322688382319/25000000000000 : ℝ)^3257 := by
    have hnat : (541367439 : ℕ)^4281*25000000000000^3257 ≤ 8322688382319^3257*1250000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      541367439 1250000000 8322688382319 25000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4126990849/10000000000 : ℝ)^4281 ≤ (31245593225961/100000000000000 : ℝ)^3257 := by
    have hnat : (4126990849 : ℕ)^4281*100000000000000^3257 ≤ 31245593225961^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4126990849 10000000000 31245593225961 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4544369819/10000000000 : ℝ)^4281 ≤ (35463653241571/100000000000000 : ℝ)^3257 := by
    have hnat : (4544369819 : ℕ)^4281*100000000000000^3257 ≤ 35463653241571^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4544369819 10000000000 35463653241571 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4281/1024 : ℝ)) 4281 3257 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(541367439/1250000000 : ℝ), (4126990849/10000000000 : ℝ), (4544369819/10000000000 : ℝ)] ![(8322688382319/25000000000000 : ℝ), (31245593225961/100000000000000 : ℝ), (35463653241571/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(541367439/1250000000 : ℝ)|^4281 ≤ (8322688382319/25000000000000 : ℝ)^3257
        have hw : |(541367439/1250000000 : ℝ)|=(541367439/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4126990849/10000000000 : ℝ)|^4281 ≤ (31245593225961/100000000000000 : ℝ)^3257
        have hw : |(4126990849/10000000000 : ℝ)|=(4126990849/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4544369819/10000000000 : ℝ)|^4281 ≤ (35463653241571/100000000000000 : ℝ)^3257
        have hw : |(4544369819/10000000000 : ℝ)|=(4544369819/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1321_s3_4 (p : ℝ) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-412056789/2000000000 : ℝ)*x 0 + (522993971/1000000000 : ℝ)*x 1 + (2714545649/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (412056789/2000000000 : ℝ)^4281 ≤ (501517291643/4000000000000 : ℝ)^3257 := by
    have hnat : (412056789 : ℕ)^4281*4000000000000^3257 ≤ 501517291643^3257*2000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      412056789 2000000000 501517291643 4000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (522993971/1000000000 : ℝ)^4281 ≤ (8531435351297/20000000000000 : ℝ)^3257 := by
    have hnat : (522993971 : ℕ)^4281*20000000000000^3257 ≤ 8531435351297^3257*1000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      522993971 1000000000 8531435351297 20000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2714545649/5000000000 : ℝ)^4281 ≤ (175019105239/390625000000 : ℝ)^3257 := by
    have hnat : (2714545649 : ℕ)^4281*390625000000^3257 ≤ 175019105239^3257*5000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2714545649 5000000000 175019105239 390625000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4281/1024 : ℝ)) 4281 3257 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-412056789/2000000000 : ℝ), (522993971/1000000000 : ℝ), (2714545649/5000000000 : ℝ)] ![(501517291643/4000000000000 : ℝ), (8531435351297/20000000000000 : ℝ), (175019105239/390625000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-412056789/2000000000 : ℝ)|^4281 ≤ (501517291643/4000000000000 : ℝ)^3257
        have hw : |(-412056789/2000000000 : ℝ)|=(412056789/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(522993971/1000000000 : ℝ)|^4281 ≤ (8531435351297/20000000000000 : ℝ)^3257
        have hw : |(522993971/1000000000 : ℝ)|=(522993971/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2714545649/5000000000 : ℝ)|^4281 ≤ (175019105239/390625000000 : ℝ)^3257
        have hw : |(2714545649/5000000000 : ℝ)|=(2714545649/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1321_s3_5 (p : ℝ) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (530184531/1000000000 : ℝ)*x 0 + (-1962971649/10000000000 : ℝ)*x 1 + (5429091509/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (530184531/1000000000 : ℝ)^4281 ≤ (43429715588209/100000000000000 : ℝ)^3257 := by
    have hnat : (530184531 : ℕ)^4281*100000000000000^3257 ≤ 43429715588209^3257*1000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      530184531 1000000000 43429715588209 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1962971649/10000000000 : ℝ)^4281 ≤ (2941347792717/25000000000000 : ℝ)^3257 := by
    have hnat : (1962971649 : ℕ)^4281*25000000000000^3257 ≤ 2941347792717^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1962971649 10000000000 2941347792717 25000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5429091509/10000000000 : ℝ)^4281 ≤ (22402446614993/50000000000000 : ℝ)^3257 := by
    have hnat : (5429091509 : ℕ)^4281*50000000000000^3257 ≤ 22402446614993^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5429091509 10000000000 22402446614993 50000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4281/1024 : ℝ)) 4281 3257 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(530184531/1000000000 : ℝ), (-1962971649/10000000000 : ℝ), (5429091509/10000000000 : ℝ)] ![(43429715588209/100000000000000 : ℝ), (2941347792717/25000000000000 : ℝ), (22402446614993/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(530184531/1000000000 : ℝ)|^4281 ≤ (43429715588209/100000000000000 : ℝ)^3257
        have hw : |(530184531/1000000000 : ℝ)|=(530184531/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1962971649/10000000000 : ℝ)|^4281 ≤ (2941347792717/25000000000000 : ℝ)^3257
        have hw : |(-1962971649/10000000000 : ℝ)|=(1962971649/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5429091509/10000000000 : ℝ)|^4281 ≤ (22402446614993/50000000000000 : ℝ)^3257
        have hw : |(5429091509/10000000000 : ℝ)|=(5429091509/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1321_s3_6 (p : ℝ) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (106036941/200000000 : ℝ)*x 0 + (339318143/625000000 : ℝ)*x 1 + (-245371369/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (106036941/200000000 : ℝ)^4281 ≤ (1737189372899/4000000000000 : ℝ)^3257 := by
    have hnat : (106036941 : ℕ)^4281*4000000000000^3257 ≤ 1737189372899^3257*200000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      106036941 200000000 1737189372899 4000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (339318143/625000000 : ℝ)^4281 ≤ (11201219996327/25000000000000 : ℝ)^3257 := by
    have hnat : (339318143 : ℕ)^4281*25000000000000^3257 ≤ 11201219996327^3257*625000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      339318143 625000000 11201219996327 25000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (245371369/1250000000 : ℝ)^4281 ≤ (5882692839927/50000000000000 : ℝ)^3257 := by
    have hnat : (245371369 : ℕ)^4281*50000000000000^3257 ≤ 5882692839927^3257*1250000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      245371369 1250000000 5882692839927 50000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4281/1024 : ℝ)) 4281 3257 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(106036941/200000000 : ℝ), (339318143/625000000 : ℝ), (-245371369/1250000000 : ℝ)] ![(1737189372899/4000000000000 : ℝ), (11201219996327/25000000000000 : ℝ), (5882692839927/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(106036941/200000000 : ℝ)|^4281 ≤ (1737189372899/4000000000000 : ℝ)^3257
        have hw : |(106036941/200000000 : ℝ)|=(106036941/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(339318143/625000000 : ℝ)|^4281 ≤ (11201219996327/25000000000000 : ℝ)^3257
        have hw : |(339318143/625000000 : ℝ)|=(339318143/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-245371369/1250000000 : ℝ)|^4281 ≤ (5882692839927/50000000000000 : ℝ)^3257
        have hw : |(-245371369/1250000000 : ℝ)|=(245371369/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1321_s3_7 (p : ℝ) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4330982893/10000000000 : ℝ)*x 0 + (4542607673/10000000000 : ℝ)*x 1 + (412876291/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4330982893/10000000000 : ℝ)^4281 ≤ (8322797956751/25000000000000 : ℝ)^3257 := by
    have hnat : (4330982893 : ℕ)^4281*25000000000000^3257 ≤ 8322797956751^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4330982893 10000000000 8322797956751 25000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4542607673/10000000000 : ℝ)^4281 ≤ (17722789653903/50000000000000 : ℝ)^3257 := by
    have hnat : (4542607673 : ℕ)^4281*50000000000000^3257 ≤ 17722789653903^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4542607673 10000000000 17722789653903 50000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (412876291/1000000000 : ℝ)^4281 ≤ (31263228845301/100000000000000 : ℝ)^3257 := by
    have hnat : (412876291 : ℕ)^4281*100000000000000^3257 ≤ 31263228845301^3257*1000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      412876291 1000000000 31263228845301 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4281/1024 : ℝ)) 4281 3257 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4330982893/10000000000 : ℝ), (4542607673/10000000000 : ℝ), (412876291/1000000000 : ℝ)] ![(8322797956751/25000000000000 : ℝ), (17722789653903/50000000000000 : ℝ), (31263228845301/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4330982893/10000000000 : ℝ)|^4281 ≤ (8322797956751/25000000000000 : ℝ)^3257
        have hw : |(4330982893/10000000000 : ℝ)|=(4330982893/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4542607673/10000000000 : ℝ)|^4281 ≤ (17722789653903/50000000000000 : ℝ)^3257
        have hw : |(4542607673/10000000000 : ℝ)|=(4542607673/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(412876291/1000000000 : ℝ)|^4281 ≤ (31263228845301/100000000000000 : ℝ)^3257
        have hw : |(412876291/1000000000 : ℝ)|=(412876291/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1321_s3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (9618859/6250000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1619/10000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (9711/100000 : ℝ)*pair X i i ≤ pair X i h) :
    (10781/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (15031/100000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (1619/10000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (9711/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (1619/10000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (9711/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (1619/10000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (9711/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (1619/10000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (9711/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (1619/10000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (9711/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (1619/10000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (9711/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hlower 2 1 (by decide)
  have fm0 := f.main 0
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm0
  have fx01 := abs_le.mp (f.maximal 0 1)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx01
  have fx02 := abs_le.mp (f.maximal 0 2)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx02
  have fm1 := f.main 1
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm1
  have fx10 := abs_le.mp (f.maximal 1 0)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx10
  have fx12 := abs_le.mp (f.maximal 1 2)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx12
  have fm2 := f.main 2
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm2
  have fx20 := abs_le.mp (f.maximal 2 0)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx20
  have fx21 := abs_le.mp (f.maximal 2 1)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx21
  have base19 : ((1 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 2).2]
  have base23 : ((1 : ℝ)*X 2 1+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 1).2]
  have base65 : ((1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).2]
  have base66 : ((-1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).1]
  have base67 : ((1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).2]
  have base68 : ((-1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).1]
  have base69 : ((1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).2]
  have base70 : ((-1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).1]
  have base71 : ((1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).2]
  have base72 : ((-1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).1]
  have base73 : ((1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).2]
  have base74 : ((-1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).1]
  have base75 : ((1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).2]
  have base76 : ((-1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).1]
  have base77 : ((1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).2]
  have base78 : ((-1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).1]
  have base79 : ((1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).2]
  have base80 : ((-1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).1]
  have base81 : ((1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).2]
  have base82 : ((-1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).1]
  have base83 : ((1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).2]
  have base84 : ((-1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).1]
  have base85 : ((1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).2]
  have base86 : ((-1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).1]
  have base87 : ((1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).2]
  have base88 : ((-1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).1]
  have base89 : ((1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).2]
  have base90 : ((-1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).1]
  have base91 : ((1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).2]
  have base92 : ((-1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).1]
  have base93 : ((1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).2]
  have base94 : ((-1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).1]
  have base95 : ((1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.2]
  have base96 : ((-1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.1]
  have hpowlo : (9711/100000 : ℝ) ^ (535/128 : ℝ) ≤ (5848975581303181/100000000000000000000 : ℝ) := by
    have hpowers : (9711/100000 : ℝ)^535 ≤ (5848975581303181/100000000000000000000 : ℝ)^128 := by
      have hnat : (9711 : ℕ)^535*100000000000000000000^128 ≤ 5848975581303181^128*100000^535 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        9711 100000 5848975581303181 100000000000000000000 535 128 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (9711/100000 : ℝ)) (X := (5848975581303181/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 535 128 (by norm_num) hpowers
    exact h
  have hpowhi : (1619/10000 : ℝ) ^ (535/128 : ℝ) ≤ (49533491121892597/100000000000000000000 : ℝ) := by
    have hpowers : (1619/10000 : ℝ)^535 ≤ (49533491121892597/100000000000000000000 : ℝ)^128 := by
      have hnat : (1619 : ℕ)^535*100000000000000000000^128 ≤ 49533491121892597^128*10000^535 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1619 10000 49533491121892597 100000000000000000000 535 128 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1619/10000 : ℝ)) (X := (49533491121892597/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 535 128 (by norm_num) hpowers
    exact h
  have hcorner00 : (50005848975581303181/50000000000000000000 : ℝ) ≤ (1000027986376223/1000000000000000 : ℝ) ^ (535/128 : ℝ) := by
    have hpowers : (50005848975581303181/50000000000000000000 : ℝ)^128 ≤ (1000027986376223/1000000000000000 : ℝ)^535 := by
      have hnat : (50005848975581303181 : ℕ)^128*1000000000000000^535 ≤ 1000027986376223^535*50000000000000000000^128 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50005848975581303181 50000000000000000000 1000027986376223 1000000000000000 128 535 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1000027986376223/1000000000000000 : ℝ)) (X := (50005848975581303181/50000000000000000000 : ℝ)) (by norm_num) 535 128 (by norm_num) hpowers
    exact h
  have hcorner10 : (50027691233351597889/50000000000000000000 : ℝ) ≤ (2000264951882651/2000000000000000 : ℝ) ^ (535/128 : ℝ) := by
    have hpowers : (50027691233351597889/50000000000000000000 : ℝ)^128 ≤ (2000264951882651/2000000000000000 : ℝ)^535 := by
      have hnat : (50027691233351597889 : ℕ)^128*2000000000000000^535 ≤ 2000264951882651^535*50000000000000000000^128 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50027691233351597889 50000000000000000000 2000264951882651 2000000000000000 128 535 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2000264951882651/2000000000000000 : ℝ)) (X := (50027691233351597889/50000000000000000000 : ℝ)) (by norm_num) 535 128 (by norm_num) hpowers
    exact h
  have hcorner11 : (50049533491121892597/50000000000000000000 : ℝ) ≤ (250059241376607/250000000000000 : ℝ) ^ (535/128 : ℝ) := by
    have hpowers : (50049533491121892597/50000000000000000000 : ℝ)^128 ≤ (250059241376607/250000000000000 : ℝ)^535 := by
      have hnat : (50049533491121892597 : ℕ)^128*250000000000000^535 ≤ 250059241376607^535*50000000000000000000^128 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50049533491121892597 50000000000000000000 250059241376607 250000000000000 128 535 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (250059241376607/250000000000000 : ℝ)) (X := (50049533491121892597/50000000000000000000 : ℝ)) (by norm_num) 535 128 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(5848975581303181/100000000000000000000 : ℝ) ≤ ((3238575963699064031/3239500000000000000 : ℝ)+2*(41795826041/25916000000000 : ℝ)*(9711/100000 : ℝ))^(535/128 : ℝ) := by
    rw [show (3238575963699064031/3239500000000000000 : ℝ)+2*(41795826041/25916000000000 : ℝ)*(9711/100000 : ℝ)=(1000027986376223/1000000000000000 : ℝ) by norm_num, show 1+2*(5848975581303181/100000000000000000000 : ℝ)=(50005848975581303181/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(49533491121892597/100000000000000000000 : ℝ)+(5848975581303181/100000000000000000000 : ℝ) ≤ ((3238575963699064031/3239500000000000000 : ℝ)+(41795826041/25916000000000 : ℝ)*((1619/10000 : ℝ)+(9711/100000 : ℝ)))^(535/128 : ℝ) := by
    rw [show (3238575963699064031/3239500000000000000 : ℝ)+(41795826041/25916000000000 : ℝ)*((1619/10000 : ℝ)+(9711/100000 : ℝ))=(2000264951882651/2000000000000000 : ℝ) by norm_num, show 1+(49533491121892597/100000000000000000000 : ℝ)+(5848975581303181/100000000000000000000 : ℝ)=(50027691233351597889/50000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(49533491121892597/100000000000000000000 : ℝ) ≤ ((3238575963699064031/3239500000000000000 : ℝ)+2*(41795826041/25916000000000 : ℝ)*(1619/10000 : ℝ))^(535/128 : ℝ) := by
    rw [show (3238575963699064031/3239500000000000000 : ℝ)+2*(41795826041/25916000000000 : ℝ)*(1619/10000 : ℝ)=(250059241376607/250000000000000 : ℝ) by norm_num, show 1+2*(49533491121892597/100000000000000000000 : ℝ)=(50049533491121892597/50000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (3238575963699064031/3239500000000000000 : ℝ)*(X 1 0+X 2 0)+(41795826041/25916000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (535/128 : ℝ)) (lo := (9711/100000 : ℝ)) (hi := (1619/10000 : ℝ)) (c := (3238575963699064031/3239500000000000000 : ℝ)) (alpha := (41795826041/25916000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (3238575963699064031/3239500000000000000 : ℝ)*(X 0 1+X 2 1)+(41795826041/25916000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (535/128 : ℝ)) (lo := (9711/100000 : ℝ)) (hi := (1619/10000 : ℝ)) (c := (3238575963699064031/3239500000000000000 : ℝ)) (alpha := (41795826041/25916000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (3238575963699064031/3239500000000000000 : ℝ)*(X 0 2+X 1 2)+(41795826041/25916000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (535/128 : ℝ)) (lo := (9711/100000 : ℝ)) (hi := (1619/10000 : ℝ)) (c := (3238575963699064031/3239500000000000000 : ℝ)) (alpha := (41795826041/25916000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-1030131641/5000000000 : ℝ)*X 0 0+(2714972301/5000000000 : ℝ)*X 0 1+(2614545847/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1321_s3_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5353455493/10000000000 : ℝ)*X 1 0+(-108148551/500000000 : ℝ)*X 1 1+(2614545877/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1321_s3_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5353455333/10000000000 : ℝ)*X 2 0+(209163683/400000000 : ℝ)*X 2 1+(-216297081/1000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1321_s3_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((541367439/1250000000 : ℝ)*X 0 0+(4126990849/10000000000 : ℝ)*X 0 1+(4544369819/10000000000 : ℝ)*X 0 2+(541367439/1250000000 : ℝ)*X 1 0+(4126990849/10000000000 : ℝ)*X 1 1+(4544369819/10000000000 : ℝ)*X 1 2+(541367439/1250000000 : ℝ)*X 2 0+(4126990849/10000000000 : ℝ)*X 2 1+(4544369819/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1321_s3_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-412056789/2000000000 : ℝ)*X 0 0+(522993971/1000000000 : ℝ)*X 0 1+(2714545649/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1321_s3_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((530184531/1000000000 : ℝ)*X 1 0+(-1962971649/10000000000 : ℝ)*X 1 1+(5429091509/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1321_s3_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((106036941/200000000 : ℝ)*X 2 0+(339318143/625000000 : ℝ)*X 2 1+(-245371369/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1321_s3_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4330982893/10000000000 : ℝ)*X 0 0+(4542607673/10000000000 : ℝ)*X 0 1+(412876291/1000000000 : ℝ)*X 0 2+(4330982893/10000000000 : ℝ)*X 1 0+(4542607673/10000000000 : ℝ)*X 1 1+(412876291/1000000000 : ℝ)*X 1 2+(4330982893/10000000000 : ℝ)*X 2 0+(4542607673/10000000000 : ℝ)*X 2 1+(412876291/1000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1321_s3_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (439305939295672298585450127/40493750000000000000000000000000 : ℝ) := by norm_num
    linear_combination (113073449/6250000000000 : ℝ)*(base19) + (809049761/50000000000000 : ℝ)*(base23) + (22630107/100000000000000 : ℝ)*(lower2) + (66392697/50000000000000 : ℝ)*(upper3) + (58554291/20000000000000 : ℝ)*(upper5) + (1843693934465461/50000000000000 : ℝ)*(major0) + (1843693934465461/50000000000000 : ℝ)*(major1) + (1843693934465461/50000000000000 : ℝ)*(major2) + (1244700246999393/25000000000000 : ℝ)*(sp0) + (2489418595161849/50000000000000 : ℝ)*(sp1) + (4978837381399359/100000000000000 : ℝ)*(sp2) + (2395921351285933/100000000000000 : ℝ)*(sp3) + (3801150131/10000000000000 : ℝ)*(sp4) + (15025452541/100000000000000 : ℝ)*(sp7) + (1197968188369237/50000000000000 : ℝ)*(f.failure) + (2489419499749441/50000000000000 : ℝ)*(f.sum) + (6792499333833/1295800000000000000000000000 : ℝ)*base65 + (1175111560802908291/161975000000000000000000000000000 : ℝ)*base67 + (143992937490816709/161975000000000000000000000000000 : ℝ)*base70 + (575085172181633291/161975000000000000000000000000000 : ℝ)*base71 + (1547003553063/323950000000000000000000000 : ℝ)*base73 + (774629009054783291/161975000000000000000000000000000 : ℝ)*base75 + (1233487884996458291/161975000000000000000000000000000 : ℝ)*base77 + (2827183108217933291/161975000000000000000000000000000 : ℝ)*base79 + (19704052213903/6479000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base88 + (609417/312500000000000000000 : ℝ)*base90 + (609417/312500000000000000000 : ℝ)*base92 + (609417/312500000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (9104539606839259783146867/3681250000000000000000000000000 : ℝ) := by norm_num
    linear_combination (969265199/100000000000000 : ℝ)*(base19) + (47676869/1562500000000 : ℝ)*(base23) + (16855119/6250000000000 : ℝ)*(upper3) + (71622329/100000000000000 : ℝ)*(lower4) + (652513/625000000000 : ℝ)*(upper5) + (929709846246909/25000000000000 : ℝ)*(major0) + (929709846246909/25000000000000 : ℝ)*(major1) + (929709846246909/25000000000000 : ℝ)*(major2) + (6982756293/50000000000000 : ℝ)*(sp1) + (44686669879/100000000000000 : ℝ)*(sp2) + (2510653104829157/50000000000000 : ℝ)*(sp4) + (5021291274880529/100000000000000 : ℝ)*(sp5) + (2510629235834409/50000000000000 : ℝ)*(sp6) + (1208186238938149/50000000000000 : ℝ)*(sp7) + (1208186238938149/50000000000000 : ℝ)*(f.failure) + (2510653104829157/50000000000000 : ℝ)*(f.sum) + (6814061905389/1619750000000000000000000000 : ℝ)*base66 + (789038898384869821/80987500000000000000000000000000 : ℝ)*base68 + (273089828342144821/80987500000000000000000000000000 : ℝ)*base70 + (1096434284651519821/80987500000000000000000000000000 : ℝ)*base72 + (10728662844347/6479000000000000000000000000 : ℝ)*base74 + (494055518608482321/80987500000000000000000000000000 : ℝ)*base76 + (566887175080967679/80987500000000000000000000000000 : ℝ)*base77 + (550810237770742679/80987500000000000000000000000000 : ℝ)*base79 + (1742071348043/3239500000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base88 + (2451991/312500000000000000000 : ℝ)*base89 + (2451991/312500000000000000000 : ℝ)*base91 + (2451991/312500000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1321_s3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (9618859/6250000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1619/10000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (9711/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (10781/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (15031/100000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1321_s3 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1321_s4_0 (p : ℝ) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-2061904581/10000000000 : ℝ)*x 0 + (5416761271/10000000000 : ℝ)*x 1 + (2620598939/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2061904581/10000000000 : ℝ)^4281 ≤ (12550897080957/100000000000000 : ℝ)^3257 := by
    have hnat : (2061904581 : ℕ)^4281*100000000000000^3257 ≤ 12550897080957^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2061904581 10000000000 12550897080957 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5416761271/10000000000 : ℝ)^4281 ≤ (11167797488217/25000000000000 : ℝ)^3257 := by
    have hnat : (5416761271 : ℕ)^4281*25000000000000^3257 ≤ 11167797488217^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5416761271 10000000000 11167797488217 25000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2620598939/5000000000 : ℝ)^4281 ≤ (21388956475927/50000000000000 : ℝ)^3257 := by
    have hnat : (2620598939 : ℕ)^4281*50000000000000^3257 ≤ 21388956475927^3257*5000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2620598939 5000000000 21388956475927 50000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4281/1024 : ℝ)) 4281 3257 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2061904581/10000000000 : ℝ), (5416761271/10000000000 : ℝ), (2620598939/5000000000 : ℝ)] ![(12550897080957/100000000000000 : ℝ), (11167797488217/25000000000000 : ℝ), (21388956475927/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2061904581/10000000000 : ℝ)|^4281 ≤ (12550897080957/100000000000000 : ℝ)^3257
        have hw : |(-2061904581/10000000000 : ℝ)|=(2061904581/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5416761271/10000000000 : ℝ)|^4281 ≤ (11167797488217/25000000000000 : ℝ)^3257
        have hw : |(5416761271/10000000000 : ℝ)|=(5416761271/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2620598939/5000000000 : ℝ)|^4281 ≤ (21388956475927/50000000000000 : ℝ)^3257
        have hw : |(2620598939/5000000000 : ℝ)|=(2620598939/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1321_s4_1 (p : ℝ) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5350106613/10000000000 : ℝ)*x 0 + (-1075714841/5000000000 : ℝ)*x 1 + (5241197653/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5350106613/10000000000 : ℝ)^4281 ≤ (1758003132009/4000000000000 : ℝ)^3257 := by
    have hnat : (5350106613 : ℕ)^4281*4000000000000^3257 ≤ 1758003132009^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5350106613 10000000000 1758003132009 4000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1075714841/5000000000 : ℝ)^4281 ≤ (13272011147451/100000000000000 : ℝ)^3257 := by
    have hnat : (1075714841 : ℕ)^4281*100000000000000^3257 ≤ 13272011147451^3257*5000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1075714841 5000000000 13272011147451 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5241197653/10000000000 : ℝ)^4281 ≤ (42777910538067/100000000000000 : ℝ)^3257 := by
    have hnat : (5241197653 : ℕ)^4281*100000000000000^3257 ≤ 42777910538067^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5241197653 10000000000 42777910538067 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4281/1024 : ℝ)) 4281 3257 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5350106613/10000000000 : ℝ), (-1075714841/5000000000 : ℝ), (5241197653/10000000000 : ℝ)] ![(1758003132009/4000000000000 : ℝ), (13272011147451/100000000000000 : ℝ), (42777910538067/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5350106613/10000000000 : ℝ)|^4281 ≤ (1758003132009/4000000000000 : ℝ)^3257
        have hw : |(5350106613/10000000000 : ℝ)|=(5350106613/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1075714841/5000000000 : ℝ)|^4281 ≤ (13272011147451/100000000000000 : ℝ)^3257
        have hw : |(-1075714841/5000000000 : ℝ)|=(1075714841/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5241197653/10000000000 : ℝ)|^4281 ≤ (42777910538067/100000000000000 : ℝ)^3257
        have hw : |(5241197653/10000000000 : ℝ)|=(5241197653/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1321_s4_2 (p : ℝ) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5350106609/10000000000 : ℝ)*x 0 + (262059869/500000000 : ℝ)*x 1 + (-2151430049/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5350106609/10000000000 : ℝ)^4281 ≤ (8790015651407/20000000000000 : ℝ)^3257 := by
    have hnat : (5350106609 : ℕ)^4281*20000000000000^3257 ≤ 8790015651407^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5350106609 10000000000 8790015651407 20000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (262059869/500000000 : ℝ)^4281 ≤ (21388953804669/50000000000000 : ℝ)^3257 := by
    have hnat : (262059869 : ℕ)^4281*50000000000000^3257 ≤ 21388953804669^3257*500000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      262059869 500000000 21388953804669 50000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2151430049/10000000000 : ℝ)^4281 ≤ (13272014123247/100000000000000 : ℝ)^3257 := by
    have hnat : (2151430049 : ℕ)^4281*100000000000000^3257 ≤ 13272014123247^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2151430049 10000000000 13272014123247 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4281/1024 : ℝ)) 4281 3257 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5350106609/10000000000 : ℝ), (262059869/500000000 : ℝ), (-2151430049/10000000000 : ℝ)] ![(8790015651407/20000000000000 : ℝ), (21388953804669/50000000000000 : ℝ), (13272014123247/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5350106609/10000000000 : ℝ)|^4281 ≤ (8790015651407/20000000000000 : ℝ)^3257
        have hw : |(5350106609/10000000000 : ℝ)|=(5350106609/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(262059869/500000000 : ℝ)|^4281 ≤ (21388953804669/50000000000000 : ℝ)^3257
        have hw : |(262059869/500000000 : ℝ)|=(262059869/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2151430049/10000000000 : ℝ)|^4281 ≤ (13272014123247/100000000000000 : ℝ)^3257
        have hw : |(-2151430049/10000000000 : ℝ)|=(2151430049/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1321_s4_3 (p : ℝ) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (866386651/2000000000 : ℝ)*x 0 + (259571403/625000000 : ℝ)*x 1 + (225898511/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (866386651/2000000000 : ℝ)^4281 ≤ (33300794107473/100000000000000 : ℝ)^3257 := by
    have hnat : (866386651 : ℕ)^4281*100000000000000^3257 ≤ 33300794107473^3257*2000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      866386651 2000000000 33300794107473 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (259571403/625000000 : ℝ)^4281 ≤ (3938262030667/12500000000000 : ℝ)^3257 := by
    have hnat : (259571403 : ℕ)^4281*12500000000000^3257 ≤ 3938262030667^3257*625000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      259571403 625000000 3938262030667 12500000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (225898511/500000000 : ℝ)^4281 ≤ (7038621925401/20000000000000 : ℝ)^3257 := by
    have hnat : (225898511 : ℕ)^4281*20000000000000^3257 ≤ 7038621925401^3257*500000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      225898511 500000000 7038621925401 20000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4281/1024 : ℝ)) 4281 3257 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(866386651/2000000000 : ℝ), (259571403/625000000 : ℝ), (225898511/500000000 : ℝ)] ![(33300794107473/100000000000000 : ℝ), (3938262030667/12500000000000 : ℝ), (7038621925401/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(866386651/2000000000 : ℝ)|^4281 ≤ (33300794107473/100000000000000 : ℝ)^3257
        have hw : |(866386651/2000000000 : ℝ)|=(866386651/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(259571403/625000000 : ℝ)|^4281 ≤ (3938262030667/12500000000000 : ℝ)^3257
        have hw : |(259571403/625000000 : ℝ)|=(259571403/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(225898511/500000000 : ℝ)|^4281 ≤ (7038621925401/20000000000000 : ℝ)^3257
        have hw : |(225898511/500000000 : ℝ)|=(225898511/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1321_s4_4 (p : ℝ) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-64434947/312500000 : ℝ)*x 0 + (5241846147/10000000000 : ℝ)*x 1 + (5416109529/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (64434947/312500000 : ℝ)^4281 ≤ (3137751719029/25000000000000 : ℝ)^3257 := by
    have hnat : (64434947 : ℕ)^4281*25000000000000^3257 ≤ 3137751719029^3257*312500000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      64434947 312500000 3137751719029 25000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5241846147/10000000000 : ℝ)^4281 ≤ (42784867680719/100000000000000 : ℝ)^3257 := by
    have hnat : (5241846147 : ℕ)^4281*100000000000000^3257 ≤ 42784867680719^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5241846147 10000000000 42784867680719 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5416109529/10000000000 : ℝ)^4281 ≤ (44664125430747/100000000000000 : ℝ)^3257 := by
    have hnat : (5416109529 : ℕ)^4281*100000000000000^3257 ≤ 44664125430747^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5416109529 10000000000 44664125430747 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4281/1024 : ℝ)) 4281 3257 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-64434947/312500000 : ℝ), (5241846147/10000000000 : ℝ), (5416109529/10000000000 : ℝ)] ![(3137751719029/25000000000000 : ℝ), (42784867680719/100000000000000 : ℝ), (44664125430747/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-64434947/312500000 : ℝ)|^4281 ≤ (3137751719029/25000000000000 : ℝ)^3257
        have hw : |(-64434947/312500000 : ℝ)|=(64434947/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5241846147/10000000000 : ℝ)|^4281 ≤ (42784867680719/100000000000000 : ℝ)^3257
        have hw : |(5241846147/10000000000 : ℝ)|=(5241846147/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5416109529/10000000000 : ℝ)|^4281 ≤ (44664125430747/100000000000000 : ℝ)^3257
        have hw : |(5416109529/10000000000 : ℝ)|=(5416109529/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1321_s4_5 (p : ℝ) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5304996573/10000000000 : ℝ)*x 0 + (-1976518117/10000000000 : ℝ)*x 1 + (1354027381/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5304996573/10000000000 : ℝ)^4281 ≤ (43463647835503/100000000000000 : ℝ)^3257 := by
    have hnat : (5304996573 : ℕ)^4281*100000000000000^3257 ≤ 43463647835503^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5304996573 10000000000 43463647835503 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1976518117/10000000000 : ℝ)^4281 ≤ (11872226780249/100000000000000 : ℝ)^3257 := by
    have hnat : (1976518117 : ℕ)^4281*100000000000000^3257 ≤ 11872226780249^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1976518117 10000000000 11872226780249 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1354027381/2500000000 : ℝ)^4281 ≤ (44664125376551/100000000000000 : ℝ)^3257 := by
    have hnat : (1354027381 : ℕ)^4281*100000000000000^3257 ≤ 44664125376551^3257*2500000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1354027381 2500000000 44664125376551 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4281/1024 : ℝ)) 4281 3257 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5304996573/10000000000 : ℝ), (-1976518117/10000000000 : ℝ), (1354027381/2500000000 : ℝ)] ![(43463647835503/100000000000000 : ℝ), (11872226780249/100000000000000 : ℝ), (44664125376551/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5304996573/10000000000 : ℝ)|^4281 ≤ (43463647835503/100000000000000 : ℝ)^3257
        have hw : |(5304996573/10000000000 : ℝ)|=(5304996573/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1976518117/10000000000 : ℝ)|^4281 ≤ (11872226780249/100000000000000 : ℝ)^3257
        have hw : |(-1976518117/10000000000 : ℝ)|=(1976518117/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1354027381/2500000000 : ℝ)|^4281 ≤ (44664125376551/100000000000000 : ℝ)^3257
        have hw : |(1354027381/2500000000 : ℝ)|=(1354027381/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1321_s4_6 (p : ℝ) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2652498293/5000000000 : ℝ)*x 0 + (5416109507/10000000000 : ℝ)*x 1 + (-1976518121/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2652498293/5000000000 : ℝ)^4281 ≤ (21731823987749/50000000000000 : ℝ)^3257 := by
    have hnat : (2652498293 : ℕ)^4281*50000000000000^3257 ≤ 21731823987749^3257*5000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2652498293 5000000000 21731823987749 50000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5416109507/10000000000 : ℝ)^4281 ≤ (11166031298071/25000000000000 : ℝ)^3257 := by
    have hnat : (5416109507 : ℕ)^4281*25000000000000^3257 ≤ 11166031298071^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5416109507 10000000000 11166031298071 25000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1976518121/10000000000 : ℝ)^4281 ≤ (11872226811829/100000000000000 : ℝ)^3257 := by
    have hnat : (1976518121 : ℕ)^4281*100000000000000^3257 ≤ 11872226811829^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1976518121 10000000000 11872226811829 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4281/1024 : ℝ)) 4281 3257 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2652498293/5000000000 : ℝ), (5416109507/10000000000 : ℝ), (-1976518121/10000000000 : ℝ)] ![(21731823987749/50000000000000 : ℝ), (11166031298071/25000000000000 : ℝ), (11872226811829/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2652498293/5000000000 : ℝ)|^4281 ≤ (21731823987749/50000000000000 : ℝ)^3257
        have hw : |(2652498293/5000000000 : ℝ)|=(2652498293/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5416109507/10000000000 : ℝ)|^4281 ≤ (11166031298071/25000000000000 : ℝ)^3257
        have hw : |(5416109507/10000000000 : ℝ)|=(5416109507/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1976518121/10000000000 : ℝ)|^4281 ≤ (11872226811829/100000000000000 : ℝ)^3257
        have hw : |(-1976518121/10000000000 : ℝ)|=(1976518121/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1321_s4_7 (p : ℝ) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1082990447/2500000000 : ℝ)*x 0 + (2258311281/5000000000 : ℝ)*x 1 + (415449721/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1082990447/2500000000 : ℝ)^4281 ≤ (33301082409827/100000000000000 : ℝ)^3257 := by
    have hnat : (1082990447 : ℕ)^4281*100000000000000^3257 ≤ 33301082409827^3257*2500000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1082990447 2500000000 33301082409827 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2258311281/5000000000 : ℝ)^4281 ≤ (17589656052823/50000000000000 : ℝ)^3257 := by
    have hnat : (2258311281 : ℕ)^4281*50000000000000^3257 ≤ 17589656052823^3257*5000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2258311281 5000000000 17589656052823 50000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (415449721/1000000000 : ℝ)^4281 ≤ (31519605472727/100000000000000 : ℝ)^3257 := by
    have hnat : (415449721 : ℕ)^4281*100000000000000^3257 ≤ 31519605472727^3257*1000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      415449721 1000000000 31519605472727 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4281/1024 : ℝ)) 4281 3257 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1082990447/2500000000 : ℝ), (2258311281/5000000000 : ℝ), (415449721/1000000000 : ℝ)] ![(33301082409827/100000000000000 : ℝ), (17589656052823/50000000000000 : ℝ), (31519605472727/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1082990447/2500000000 : ℝ)|^4281 ≤ (33301082409827/100000000000000 : ℝ)^3257
        have hw : |(1082990447/2500000000 : ℝ)|=(1082990447/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2258311281/5000000000 : ℝ)|^4281 ≤ (17589656052823/50000000000000 : ℝ)^3257
        have hw : |(2258311281/5000000000 : ℝ)|=(2258311281/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(415449721/1000000000 : ℝ)|^4281 ≤ (31519605472727/100000000000000 : ℝ)^3257
        have hw : |(415449721/1000000000 : ℝ)|=(415449721/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1321_s4 (p A d : ℝ) (hA : A ≤ 3) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (9618859/6250000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (15031/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10781/100000 : ℝ)*pair X i i ≤ pair X i h) :
    (69/625 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (3689/25000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (15031/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (10781/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (15031/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (10781/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (15031/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (10781/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (15031/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (10781/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (15031/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (10781/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (15031/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (10781/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hlower 2 1 (by decide)
  have fm0 := f.main 0
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm0
  have fx01 := abs_le.mp (f.maximal 0 1)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx01
  have fx02 := abs_le.mp (f.maximal 0 2)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx02
  have fm1 := f.main 1
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm1
  have fx10 := abs_le.mp (f.maximal 1 0)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx10
  have fx12 := abs_le.mp (f.maximal 1 2)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx12
  have fm2 := f.main 2
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm2
  have fx20 := abs_le.mp (f.maximal 2 0)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx20
  have fx21 := abs_le.mp (f.maximal 2 1)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx21
  have base19 : ((1 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 2).2]
  have base23 : ((1 : ℝ)*X 2 1+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 1).2]
  have base65 : ((1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).2]
  have base66 : ((-1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).1]
  have base67 : ((1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).2]
  have base68 : ((-1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).1]
  have base69 : ((1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).2]
  have base70 : ((-1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).1]
  have base71 : ((1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).2]
  have base72 : ((-1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).1]
  have base73 : ((1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).2]
  have base74 : ((-1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).1]
  have base75 : ((1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).2]
  have base76 : ((-1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).1]
  have base77 : ((1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).2]
  have base78 : ((-1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).1]
  have base79 : ((1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).2]
  have base80 : ((-1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).1]
  have base81 : ((1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).2]
  have base82 : ((-1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).1]
  have base83 : ((1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).2]
  have base84 : ((-1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).1]
  have base85 : ((1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).2]
  have base86 : ((-1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).1]
  have base87 : ((1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).2]
  have base88 : ((-1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).1]
  have base89 : ((1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).2]
  have base90 : ((-1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).1]
  have base91 : ((1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).2]
  have base92 : ((-1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).1]
  have base93 : ((1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).2]
  have base94 : ((-1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).1]
  have base95 : ((1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.2]
  have base96 : ((-1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.1]
  have hpowlo : (10781/100000 : ℝ) ^ (535/128 : ℝ) ≤ (9053512519718187/100000000000000000000 : ℝ) := by
    have hpowers : (10781/100000 : ℝ)^535 ≤ (9053512519718187/100000000000000000000 : ℝ)^128 := by
      have hnat : (10781 : ℕ)^535*100000000000000000000^128 ≤ 9053512519718187^128*100000^535 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10781 100000 9053512519718187 100000000000000000000 535 128 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (10781/100000 : ℝ)) (X := (9053512519718187/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 535 128 (by norm_num) hpowers
    exact h
  have hpowhi : (15031/100000 : ℝ) ^ (535/128 : ℝ) ≤ (18156683044214831/50000000000000000000 : ℝ) := by
    have hpowers : (15031/100000 : ℝ)^535 ≤ (18156683044214831/50000000000000000000 : ℝ)^128 := by
      have hnat : (15031 : ℕ)^535*50000000000000000000^128 ≤ 18156683044214831^128*100000^535 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        15031 100000 18156683044214831 50000000000000000000 535 128 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (15031/100000 : ℝ)) (X := (18156683044214831/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 535 128 (by norm_num) hpowers
    exact h
  have hcorner00 : (50009053512519718187/50000000000000000000 : ℝ) ≤ (200008663699409/200000000000000 : ℝ) ^ (535/128 : ℝ) := by
    have hpowers : (50009053512519718187/50000000000000000000 : ℝ)^128 ≤ (200008663699409/200000000000000 : ℝ)^535 := by
      have hnat : (50009053512519718187 : ℕ)^128*200000000000000^535 ≤ 200008663699409^535*50000000000000000000^128 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50009053512519718187 50000000000000000000 200008663699409 200000000000000 128 535 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (200008663699409/200000000000000 : ℝ)) (X := (50009053512519718187/50000000000000000000 : ℝ)) (by norm_num) 535 128 (by norm_num) hpowers
    exact h
  have hcorner10 : (100045366878608147849/100000000000000000000 : ℝ) ≤ (2000217045183469/2000000000000000 : ℝ) ^ (535/128 : ℝ) := by
    have hpowers : (100045366878608147849/100000000000000000000 : ℝ)^128 ≤ (2000217045183469/2000000000000000 : ℝ)^535 := by
      have hnat : (100045366878608147849 : ℕ)^128*2000000000000000^535 ≤ 2000217045183469^535*100000000000000000000^128 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100045366878608147849 100000000000000000000 2000217045183469 2000000000000000 128 535 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2000217045183469/2000000000000000 : ℝ)) (X := (100045366878608147849/100000000000000000000 : ℝ)) (by norm_num) 535 128 (by norm_num) hpowers
    exact h
  have hcorner11 : (25018156683044214831/25000000000000000000 : ℝ) ≤ (125021715835803/125000000000000 : ℝ) ^ (535/128 : ℝ) := by
    have hpowers : (25018156683044214831/25000000000000000000 : ℝ)^128 ≤ (125021715835803/125000000000000 : ℝ)^535 := by
      have hnat : (25018156683044214831 : ℕ)^128*125000000000000^535 ≤ 125021715835803^535*25000000000000000000^128 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25018156683044214831 25000000000000000000 125021715835803 125000000000000 128 535 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (125021715835803/125000000000000 : ℝ)) (X := (25018156683044214831/25000000000000000000 : ℝ)) (by norm_num) 535 128 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(9053512519718187/100000000000000000000 : ℝ) ≤ ((4248778172922746251/4250000000000000000 : ℝ)+2*(130408189379/85000000000000 : ℝ)*(10781/100000 : ℝ))^(535/128 : ℝ) := by
    rw [show (4248778172922746251/4250000000000000000 : ℝ)+2*(130408189379/85000000000000 : ℝ)*(10781/100000 : ℝ)=(200008663699409/200000000000000 : ℝ) by norm_num, show 1+2*(9053512519718187/100000000000000000000 : ℝ)=(50009053512519718187/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(18156683044214831/50000000000000000000 : ℝ)+(9053512519718187/100000000000000000000 : ℝ) ≤ ((4248778172922746251/4250000000000000000 : ℝ)+(130408189379/85000000000000 : ℝ)*((15031/100000 : ℝ)+(10781/100000 : ℝ)))^(535/128 : ℝ) := by
    rw [show (4248778172922746251/4250000000000000000 : ℝ)+(130408189379/85000000000000 : ℝ)*((15031/100000 : ℝ)+(10781/100000 : ℝ))=(2000217045183469/2000000000000000 : ℝ) by norm_num, show 1+(18156683044214831/50000000000000000000 : ℝ)+(9053512519718187/100000000000000000000 : ℝ)=(100045366878608147849/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(18156683044214831/50000000000000000000 : ℝ) ≤ ((4248778172922746251/4250000000000000000 : ℝ)+2*(130408189379/85000000000000 : ℝ)*(15031/100000 : ℝ))^(535/128 : ℝ) := by
    rw [show (4248778172922746251/4250000000000000000 : ℝ)+2*(130408189379/85000000000000 : ℝ)*(15031/100000 : ℝ)=(125021715835803/125000000000000 : ℝ) by norm_num, show 1+2*(18156683044214831/50000000000000000000 : ℝ)=(25018156683044214831/25000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (4248778172922746251/4250000000000000000 : ℝ)*(X 1 0+X 2 0)+(130408189379/85000000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (535/128 : ℝ)) (lo := (10781/100000 : ℝ)) (hi := (15031/100000 : ℝ)) (c := (4248778172922746251/4250000000000000000 : ℝ)) (alpha := (130408189379/85000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (4248778172922746251/4250000000000000000 : ℝ)*(X 0 1+X 2 1)+(130408189379/85000000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (535/128 : ℝ)) (lo := (10781/100000 : ℝ)) (hi := (15031/100000 : ℝ)) (c := (4248778172922746251/4250000000000000000 : ℝ)) (alpha := (130408189379/85000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (4248778172922746251/4250000000000000000 : ℝ)*(X 0 2+X 1 2)+(130408189379/85000000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (535/128 : ℝ)) (lo := (10781/100000 : ℝ)) (hi := (15031/100000 : ℝ)) (c := (4248778172922746251/4250000000000000000 : ℝ)) (alpha := (130408189379/85000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-2061904581/10000000000 : ℝ)*X 0 0+(5416761271/10000000000 : ℝ)*X 0 1+(2620598939/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1321_s4_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5350106613/10000000000 : ℝ)*X 1 0+(-1075714841/5000000000 : ℝ)*X 1 1+(5241197653/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1321_s4_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5350106609/10000000000 : ℝ)*X 2 0+(262059869/500000000 : ℝ)*X 2 1+(-2151430049/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1321_s4_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((866386651/2000000000 : ℝ)*X 0 0+(259571403/625000000 : ℝ)*X 0 1+(225898511/500000000 : ℝ)*X 0 2+(866386651/2000000000 : ℝ)*X 1 0+(259571403/625000000 : ℝ)*X 1 1+(225898511/500000000 : ℝ)*X 1 2+(866386651/2000000000 : ℝ)*X 2 0+(259571403/625000000 : ℝ)*X 2 1+(225898511/500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1321_s4_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-64434947/312500000 : ℝ)*X 0 0+(5241846147/10000000000 : ℝ)*X 0 1+(5416109529/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1321_s4_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((5304996573/10000000000 : ℝ)*X 1 0+(-1976518117/10000000000 : ℝ)*X 1 1+(1354027381/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1321_s4_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((2652498293/5000000000 : ℝ)*X 2 0+(5416109507/10000000000 : ℝ)*X 2 1+(-1976518121/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1321_s4_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((1082990447/2500000000 : ℝ)*X 0 0+(2258311281/5000000000 : ℝ)*X 0 1+(415449721/1000000000 : ℝ)*X 0 2+(1082990447/2500000000 : ℝ)*X 1 0+(2258311281/5000000000 : ℝ)*X 1 1+(415449721/1000000000 : ℝ)*X 1 2+(1082990447/2500000000 : ℝ)*X 2 0+(2258311281/5000000000 : ℝ)*X 2 1+(415449721/1000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1321_s4_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (1049850212010721229537993871/212500000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (1398621077/100000000000000 : ℝ)*(base19) + (1390569037/100000000000000 : ℝ)*(base23) + (43475813/25000000000000 : ℝ)*(upper3) + (13508733/50000000000000 : ℝ)*(lower4) + (4218523425891931/100000000000000 : ℝ)*(major0) + (4218523425891931/100000000000000 : ℝ)*(major1) + (4218523425891931/100000000000000 : ℝ)*(major2) + (2847988058788533/50000000000000 : ℝ)*(sp0) + (1139199100323283/20000000000000 : ℝ)*(sp1) + (5695989070524111/100000000000000 : ℝ)*(sp2) + (68525837346691/2500000000000 : ℝ)*(sp3) + (20782660427/100000000000000 : ℝ)*(sp4) + (1287828869/20000000000000 : ℝ)*(sp6) + (2036624541/12500000000000 : ℝ)*(sp7) + (85657805839499/3125000000000 : ℝ)*(f.failure) + (5695996900237493/100000000000000 : ℝ)*(f.sum) + (2518139083349/4250000000000000000000000000 : ℝ)*base65 + (167667902089932393/25000000000000000000000000000000 : ℝ)*base67 + (146447157089932393/25000000000000000000000000000000 : ℝ)*base69 + (487286293389932393/25000000000000000000000000000000 : ℝ)*base71 + (1073610359651/4250000000000000000000000000 : ℝ)*base74 + (433004677989932393/25000000000000000000000000000000 : ℝ)*base75 + (330778709039932393/25000000000000000000000000000000 : ℝ)*base77 + (103820866089932393/25000000000000000000000000000000 : ℝ)*base79 + (14437897392849/4250000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base86 + (523593/39062500000000000000 : ℝ)*base90 + (523593/39062500000000000000 : ℝ)*base92 + (523593/39062500000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (458794813666976763554357859/53125000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (191357331/12500000000000 : ℝ)*(base19) + (66698813/4000000000000 : ℝ)*(base23) + (88002929/50000000000000 : ℝ)*(upper3) + (1136039/2000000000000 : ℝ)*(lower4) + (185155277/100000000000000 : ℝ)*(upper5) + (2124978520477797/50000000000000 : ℝ)*(major0) + (2124978520477797/50000000000000 : ℝ)*(major1) + (2124978520477797/50000000000000 : ℝ)*(major2) + (29892411383/100000000000000 : ℝ)*(sp1) + (31712534479/100000000000000 : ℝ)*(sp2) + (5738439537480757/100000000000000 : ℝ)*(sp4) + (229536324568429/4000000000000 : ℝ)*(sp5) + (5738406157475953/100000000000000 : ℝ)*(sp6) + (43148035258737/1562500000000 : ℝ)*(sp7) + (43148035258737/1562500000000 : ℝ)*(f.failure) + (5738439537480757/100000000000000 : ℝ)*(f.sum) + (4164873674063/2125000000000000000000000000 : ℝ)*base65 + (86844019198462409/12500000000000000000000000000000 : ℝ)*base68 + (87530817826537591/12500000000000000000000000000000 : ℝ)*base69 + (114622832139037591/12500000000000000000000000000000 : ℝ)*base71 + (6828407612531/1062500000000000000000000000 : ℝ)*base74 + (214234623501537591/12500000000000000000000000000000 : ℝ)*base75 + (41488495076537591/12500000000000000000000000000000 : ℝ)*base77 + (106974019401537591/12500000000000000000000000000000 : ℝ)*base79 + (702141039063/2125000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base86 + (10959/19531250000000000000 : ℝ)*base90 + (10959/19531250000000000000 : ℝ)*base92 + (10959/19531250000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1321_s4 (p A d : ℝ) (hA : A ≤ 3) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (9618859/6250000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (15031/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10781/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (69/625 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (3689/25000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1321_s4 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1321_s5_0 (p : ℝ) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-1031097387/5000000000 : ℝ)*x 0 + (1353564561/2500000000 : ℝ)*x 1 + (1310877549/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1031097387/5000000000 : ℝ)^4281 ≤ (12553218909867/100000000000000 : ℝ)^3257 := by
    have hnat : (1031097387 : ℕ)^4281*100000000000000^3257 ≤ 12553218909867^3257*5000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1031097387 5000000000 12553218909867 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1353564561/2500000000 : ℝ)^4281 ≤ (11161014996279/25000000000000 : ℝ)^3257 := by
    have hnat : (1353564561 : ℕ)^4281*25000000000000^3257 ≤ 11161014996279^3257*2500000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1353564561 2500000000 11161014996279 25000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1310877549/2500000000 : ℝ)^4281 ≤ (1337585034079/3125000000000 : ℝ)^3257 := by
    have hnat : (1310877549 : ℕ)^4281*3125000000000^3257 ≤ 1337585034079^3257*2500000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1310877549 2500000000 1337585034079 3125000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4281/1024 : ℝ)) 4281 3257 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1031097387/5000000000 : ℝ), (1353564561/2500000000 : ℝ), (1310877549/2500000000 : ℝ)] ![(12553218909867/100000000000000 : ℝ), (11161014996279/25000000000000 : ℝ), (1337585034079/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1031097387/5000000000 : ℝ)|^4281 ≤ (12553218909867/100000000000000 : ℝ)^3257
        have hw : |(-1031097387/5000000000 : ℝ)|=(1031097387/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1353564561/2500000000 : ℝ)|^4281 ≤ (11161014996279/25000000000000 : ℝ)^3257
        have hw : |(1353564561/2500000000 : ℝ)|=(1353564561/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1310877549/2500000000 : ℝ)|^4281 ≤ (1337585034079/3125000000000 : ℝ)^3257
        have hw : |(1310877549/2500000000 : ℝ)|=(1310877549/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1321_s5_1 (p : ℝ) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (106989387/200000000 : ℝ)*x 0 + (-1074609031/5000000000 : ℝ)*x 1 + (2621755101/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (106989387/200000000 : ℝ)^4281 ≤ (10985799389621/25000000000000 : ℝ)^3257 := by
    have hnat : (106989387 : ℕ)^4281*25000000000000^3257 ≤ 10985799389621^3257*200000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      106989387 200000000 10985799389621 25000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1074609031/5000000000 : ℝ)^4281 ≤ (207095019821/1562500000000 : ℝ)^3257 := by
    have hnat : (1074609031 : ℕ)^4281*1562500000000^3257 ≤ 207095019821^3257*5000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1074609031 5000000000 207095019821 1562500000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2621755101/5000000000 : ℝ)^4281 ≤ (8560544230981/20000000000000 : ℝ)^3257 := by
    have hnat : (2621755101 : ℕ)^4281*20000000000000^3257 ≤ 8560544230981^3257*5000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2621755101 5000000000 8560544230981 20000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4281/1024 : ℝ)) 4281 3257 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(106989387/200000000 : ℝ), (-1074609031/5000000000 : ℝ), (2621755101/5000000000 : ℝ)] ![(10985799389621/25000000000000 : ℝ), (207095019821/1562500000000 : ℝ), (8560544230981/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(106989387/200000000 : ℝ)|^4281 ≤ (10985799389621/25000000000000 : ℝ)^3257
        have hw : |(106989387/200000000 : ℝ)|=(106989387/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1074609031/5000000000 : ℝ)|^4281 ≤ (207095019821/1562500000000 : ℝ)^3257
        have hw : |(-1074609031/5000000000 : ℝ)|=(1074609031/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2621755101/5000000000 : ℝ)|^4281 ≤ (8560544230981/20000000000000 : ℝ)^3257
        have hw : |(2621755101/5000000000 : ℝ)|=(2621755101/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1321_s5_2 (p : ℝ) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1337367351/2500000000 : ℝ)*x 0 + (5243510173/10000000000 : ℝ)*x 1 + (-537304507/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1337367351/2500000000 : ℝ)^4281 ≤ (4394319814153/10000000000000 : ℝ)^3257 := by
    have hnat : (1337367351 : ℕ)^4281*10000000000000^3257 ≤ 4394319814153^3257*2500000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1337367351 2500000000 4394319814153 10000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5243510173/10000000000 : ℝ)^4281 ≤ (42802720843751/100000000000000 : ℝ)^3257 := by
    have hnat : (5243510173 : ℕ)^4281*100000000000000^3257 ≤ 42802720843751^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5243510173 10000000000 42802720843751 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (537304507/2500000000 : ℝ)^4281 ≤ (13254080992947/100000000000000 : ℝ)^3257 := by
    have hnat : (537304507 : ℕ)^4281*100000000000000^3257 ≤ 13254080992947^3257*2500000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      537304507 2500000000 13254080992947 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4281/1024 : ℝ)) 4281 3257 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1337367351/2500000000 : ℝ), (5243510173/10000000000 : ℝ), (-537304507/2500000000 : ℝ)] ![(4394319814153/10000000000000 : ℝ), (42802720843751/100000000000000 : ℝ), (13254080992947/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1337367351/2500000000 : ℝ)|^4281 ≤ (4394319814153/10000000000000 : ℝ)^3257
        have hw : |(1337367351/2500000000 : ℝ)|=(1337367351/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5243510173/10000000000 : ℝ)|^4281 ≤ (42802720843751/100000000000000 : ℝ)^3257
        have hw : |(5243510173/10000000000 : ℝ)|=(5243510173/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-537304507/2500000000 : ℝ)|^4281 ≤ (13254080992947/100000000000000 : ℝ)^3257
        have hw : |(-537304507/2500000000 : ℝ)|=(537304507/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1321_s5_3 (p : ℝ) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2166053731/5000000000 : ℝ)*x 0 + (4158124347/10000000000 : ℝ)*x 1 + (4512944757/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2166053731/5000000000 : ℝ)^4281 ≤ (16651277167179/50000000000000 : ℝ)^3257 := by
    have hnat : (2166053731 : ℕ)^4281*50000000000000^3257 ≤ 16651277167179^3257*5000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2166053731 5000000000 16651277167179 50000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4158124347/10000000000 : ℝ)^4281 ≤ (31555780870813/100000000000000 : ℝ)^3257 := by
    have hnat : (4158124347 : ℕ)^4281*100000000000000^3257 ≤ 31555780870813^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4158124347 10000000000 31555780870813 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4512944757/10000000000 : ℝ)^4281 ≤ (17570832391079/50000000000000 : ℝ)^3257 := by
    have hnat : (4512944757 : ℕ)^4281*50000000000000^3257 ≤ 17570832391079^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4512944757 10000000000 17570832391079 50000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4281/1024 : ℝ)) 4281 3257 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2166053731/5000000000 : ℝ), (4158124347/10000000000 : ℝ), (4512944757/10000000000 : ℝ)] ![(16651277167179/50000000000000 : ℝ), (31555780870813/100000000000000 : ℝ), (17570832391079/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2166053731/5000000000 : ℝ)|^4281 ≤ (16651277167179/50000000000000 : ℝ)^3257
        have hw : |(2166053731/5000000000 : ℝ)|=(2166053731/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4158124347/10000000000 : ℝ)|^4281 ≤ (31555780870813/100000000000000 : ℝ)^3257
        have hw : |(4158124347/10000000000 : ℝ)|=(4158124347/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4512944757/10000000000 : ℝ)|^4281 ≤ (17570832391079/50000000000000 : ℝ)^3257
        have hw : |(4512944757/10000000000 : ℝ)|=(4512944757/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1321_s5_4 (p : ℝ) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-2062207351/10000000000 : ℝ)*x 0 + (5244123697/10000000000 : ℝ)*x 1 + (1082728317/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2062207351/10000000000 : ℝ)^4281 ≤ (6276659770269/50000000000000 : ℝ)^3257 := by
    have hnat : (2062207351 : ℕ)^4281*50000000000000^3257 ≤ 6276659770269^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2062207351 10000000000 6276659770269 50000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5244123697/10000000000 : ℝ)^4281 ≤ (42809303728857/100000000000000 : ℝ)^3257 := by
    have hnat : (5244123697 : ℕ)^4281*100000000000000^3257 ≤ 42809303728857^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5244123697 10000000000 42809303728857 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1082728317/2000000000 : ℝ)^4281 ≤ (4463737670777/10000000000000 : ℝ)^3257 := by
    have hnat : (1082728317 : ℕ)^4281*10000000000000^3257 ≤ 4463737670777^3257*2000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1082728317 2000000000 4463737670777 10000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4281/1024 : ℝ)) 4281 3257 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2062207351/10000000000 : ℝ), (5244123697/10000000000 : ℝ), (1082728317/2000000000 : ℝ)] ![(6276659770269/50000000000000 : ℝ), (42809303728857/100000000000000 : ℝ), (4463737670777/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2062207351/10000000000 : ℝ)|^4281 ≤ (6276659770269/50000000000000 : ℝ)^3257
        have hw : |(-2062207351/10000000000 : ℝ)|=(2062207351/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5244123697/10000000000 : ℝ)|^4281 ≤ (42809303728857/100000000000000 : ℝ)^3257
        have hw : |(5244123697/10000000000 : ℝ)|=(5244123697/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1082728317/2000000000 : ℝ)|^4281 ≤ (4463737670777/10000000000000 : ℝ)^3257
        have hw : |(1082728317/2000000000 : ℝ)|=(1082728317/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1321_s5_5 (p : ℝ) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (165799907/312500000 : ℝ)*x 0 + (-1979086627/10000000000 : ℝ)*x 1 + (5413641543/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (165799907/312500000 : ℝ)^4281 ≤ (43470114105497/100000000000000 : ℝ)^3257 := by
    have hnat : (165799907 : ℕ)^4281*100000000000000^3257 ≤ 43470114105497^3257*312500000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      165799907 312500000 43470114105497 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1979086627/10000000000 : ℝ)^4281 ≤ (743281851363/6250000000000 : ℝ)^3257 := by
    have hnat : (1979086627 : ℕ)^4281*6250000000000^3257 ≤ 743281851363^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1979086627 10000000000 743281851363 6250000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5413641543/10000000000 : ℝ)^4281 ≤ (44637376252587/100000000000000 : ℝ)^3257 := by
    have hnat : (5413641543 : ℕ)^4281*100000000000000^3257 ≤ 44637376252587^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5413641543 10000000000 44637376252587 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4281/1024 : ℝ)) 4281 3257 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(165799907/312500000 : ℝ), (-1979086627/10000000000 : ℝ), (5413641543/10000000000 : ℝ)] ![(43470114105497/100000000000000 : ℝ), (743281851363/6250000000000 : ℝ), (44637376252587/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(165799907/312500000 : ℝ)|^4281 ≤ (43470114105497/100000000000000 : ℝ)^3257
        have hw : |(165799907/312500000 : ℝ)|=(165799907/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1979086627/10000000000 : ℝ)|^4281 ≤ (743281851363/6250000000000 : ℝ)^3257
        have hw : |(-1979086627/10000000000 : ℝ)|=(1979086627/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5413641543/10000000000 : ℝ)|^4281 ≤ (44637376252587/100000000000000 : ℝ)^3257
        have hw : |(5413641543/10000000000 : ℝ)|=(5413641543/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1321_s5_6 (p : ℝ) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1061119393/2000000000 : ℝ)*x 0 + (2706820799/5000000000 : ℝ)*x 1 + (-247385829/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1061119393/2000000000 : ℝ)^4281 ≤ (43470113470113/100000000000000 : ℝ)^3257 := by
    have hnat : (1061119393 : ℕ)^4281*100000000000000^3257 ≤ 43470113470113^3257*2000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1061119393 2000000000 43470113470113 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2706820799/5000000000 : ℝ)^4281 ≤ (2231868842433/5000000000000 : ℝ)^3257 := by
    have hnat : (2706820799 : ℕ)^4281*5000000000000^3257 ≤ 2231868842433^3257*5000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2706820799 5000000000 2231868842433 5000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (247385829/1250000000 : ℝ)^4281 ≤ (118925096613/1000000000000 : ℝ)^3257 := by
    have hnat : (247385829 : ℕ)^4281*1000000000000^3257 ≤ 118925096613^3257*1250000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      247385829 1250000000 118925096613 1000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4281/1024 : ℝ)) 4281 3257 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1061119393/2000000000 : ℝ), (2706820799/5000000000 : ℝ), (-247385829/1250000000 : ℝ)] ![(43470113470113/100000000000000 : ℝ), (2231868842433/5000000000000 : ℝ), (118925096613/1000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1061119393/2000000000 : ℝ)|^4281 ≤ (43470113470113/100000000000000 : ℝ)^3257
        have hw : |(1061119393/2000000000 : ℝ)|=(1061119393/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2706820799/5000000000 : ℝ)|^4281 ≤ (2231868842433/5000000000000 : ℝ)^3257
        have hw : |(2706820799/5000000000 : ℝ)|=(2706820799/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-247385829/1250000000 : ℝ)|^4281 ≤ (118925096613/1000000000000 : ℝ)^3257
        have hw : |(-247385829/1250000000 : ℝ)|=(247385829/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1321_s5_7 (p : ℝ) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4332133613/10000000000 : ℝ)*x 0 + (4511669913/10000000000 : ℝ)*x 1 + (4159405827/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4332133613/10000000000 : ℝ)^4281 ≤ (33302818571891/100000000000000 : ℝ)^3257 := by
    have hnat : (4332133613 : ℕ)^4281*100000000000000^3257 ≤ 33302818571891^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4332133613 10000000000 33302818571891 100000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4511669913/10000000000 : ℝ)^4281 ≤ (7025723455019/20000000000000 : ℝ)^3257 := by
    have hnat : (4511669913 : ℕ)^4281*20000000000000^3257 ≤ 7025723455019^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4511669913 10000000000 7025723455019 20000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4159405827/10000000000 : ℝ)^4281 ≤ (1578428206801/5000000000000 : ℝ)^3257 := by
    have hnat : (4159405827 : ℕ)^4281*5000000000000^3257 ≤ 1578428206801^3257*10000000000^4281 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4159405827 10000000000 1578428206801 5000000000000 4281 3257 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4281/1024 : ℝ)) 4281 3257 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4332133613/10000000000 : ℝ), (4511669913/10000000000 : ℝ), (4159405827/10000000000 : ℝ)] ![(33302818571891/100000000000000 : ℝ), (7025723455019/20000000000000 : ℝ), (1578428206801/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4332133613/10000000000 : ℝ)|^4281 ≤ (33302818571891/100000000000000 : ℝ)^3257
        have hw : |(4332133613/10000000000 : ℝ)|=(4332133613/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4511669913/10000000000 : ℝ)|^4281 ≤ (7025723455019/20000000000000 : ℝ)^3257
        have hw : |(4511669913/10000000000 : ℝ)|=(4511669913/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4159405827/10000000000 : ℝ)|^4281 ≤ (1578428206801/5000000000000 : ℝ)^3257
        have hw : |(4159405827/10000000000 : ℝ)|=(4159405827/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1321_s5 (p A d : ℝ) (hA : A ≤ 3) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (9618859/6250000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3689/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (69/625 : ℝ)*pair X i i ≤ pair X i h) :
    (11089/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (14703/100000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (3689/25000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (69/625 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (3689/25000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (69/625 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (3689/25000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (69/625 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (3689/25000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (69/625 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (3689/25000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (69/625 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (3689/25000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (69/625 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hlower 2 1 (by decide)
  have fm0 := f.main 0
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm0
  have fx01 := abs_le.mp (f.maximal 0 1)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx01
  have fx02 := abs_le.mp (f.maximal 0 2)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx02
  have fm1 := f.main 1
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm1
  have fx10 := abs_le.mp (f.maximal 1 0)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx10
  have fx12 := abs_le.mp (f.maximal 1 2)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx12
  have fm2 := f.main 2
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm2
  have fx20 := abs_le.mp (f.maximal 2 0)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx20
  have fx21 := abs_le.mp (f.maximal 2 1)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx21
  have base19 : ((1 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 2).2]
  have base23 : ((1 : ℝ)*X 2 1+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 1).2]
  have base65 : ((1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).2]
  have base66 : ((-1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).1]
  have base67 : ((1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).2]
  have base68 : ((-1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).1]
  have base69 : ((1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).2]
  have base70 : ((-1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).1]
  have base71 : ((1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).2]
  have base72 : ((-1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).1]
  have base73 : ((1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).2]
  have base74 : ((-1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).1]
  have base75 : ((1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).2]
  have base76 : ((-1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).1]
  have base77 : ((1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).2]
  have base78 : ((-1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).1]
  have base79 : ((1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).2]
  have base80 : ((-1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).1]
  have base81 : ((1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).2]
  have base82 : ((-1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).1]
  have base83 : ((1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).2]
  have base84 : ((-1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).1]
  have base85 : ((1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).2]
  have base86 : ((-1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).1]
  have base87 : ((1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).2]
  have base88 : ((-1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).1]
  have base89 : ((1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).2]
  have base90 : ((-1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).1]
  have base91 : ((1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).2]
  have base92 : ((-1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).1]
  have base93 : ((1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).2]
  have base94 : ((-1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).1]
  have base95 : ((1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.2]
  have base96 : ((-1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.1]
  have hpowlo : (69/625 : ℝ) ^ (535/128 : ℝ) ≤ (4998961629848311/50000000000000000000 : ℝ) := by
    have hpowers : (69/625 : ℝ)^535 ≤ (4998961629848311/50000000000000000000 : ℝ)^128 := by
      have hnat : (69 : ℕ)^535*50000000000000000000^128 ≤ 4998961629848311^128*625^535 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        69 625 4998961629848311 50000000000000000000 535 128 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (69/625 : ℝ)) (X := (4998961629848311/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 535 128 (by norm_num) hpowers
    exact h
  have hpowhi : (3689/25000 : ℝ) ^ (535/128 : ℝ) ≤ (1680810081223623/5000000000000000000 : ℝ) := by
    have hpowers : (3689/25000 : ℝ)^535 ≤ (1680810081223623/5000000000000000000 : ℝ)^128 := by
      have hnat : (3689 : ℕ)^535*5000000000000000000^128 ≤ 1680810081223623^128*25000^535 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3689 25000 1680810081223623 5000000000000000000 535 128 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (3689/25000 : ℝ)) (X := (1680810081223623/5000000000000000000 : ℝ)) (by norm_num) (by norm_num) 535 128 (by norm_num) hpowers
    exact h
  have hcorner00 : (25004998961629848311/25000000000000000000 : ℝ) ≤ (250011959222929/250000000000000 : ℝ) ^ (535/128 : ℝ) := by
    have hpowers : (25004998961629848311/25000000000000000000 : ℝ)^128 ≤ (250011959222929/250000000000000 : ℝ)^535 := by
      have hnat : (25004998961629848311 : ℕ)^128*250000000000000^535 ≤ 250011959222929^535*25000000000000000000^128 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25004998961629848311 25000000000000000000 250011959222929 250000000000000 128 535 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (250011959222929/250000000000000 : ℝ)) (X := (25004998961629848311/25000000000000000000 : ℝ)) (by norm_num) 535 128 (by norm_num) hpowers
    exact h
  have hcorner10 : (50021807062442084541/50000000000000000000 : ℝ) ≤ (10001043305062773/10000000000000000 : ℝ) ^ (535/128 : ℝ) := by
    have hpowers : (50021807062442084541/50000000000000000000 : ℝ)^128 ≤ (10001043305062773/10000000000000000 : ℝ)^535 := by
      have hnat : (50021807062442084541 : ℕ)^128*10000000000000000^535 ≤ 10001043305062773^535*50000000000000000000^128 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50021807062442084541 50000000000000000000 10001043305062773 10000000000000000 128 535 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001043305062773/10000000000000000 : ℝ)) (X := (50021807062442084541/50000000000000000000 : ℝ)) (by norm_num) 535 128 (by norm_num) hpowers
    exact h
  have hcorner11 : (2501680810081223623/2500000000000000000 : ℝ) ≤ (5000804120604193/5000000000000000 : ℝ) ^ (535/128 : ℝ) := by
    have hpowers : (2501680810081223623/2500000000000000000 : ℝ)^128 ≤ (5000804120604193/5000000000000000 : ℝ)^535 := by
      have hnat : (2501680810081223623 : ℕ)^128*5000000000000000^535 ≤ 5000804120604193^535*2500000000000000000^128 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2501680810081223623 2500000000000000000 5000804120604193 5000000000000000 128 535 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000804120604193/5000000000000000 : ℝ)) (X := (2501680810081223623/2500000000000000000 : ℝ)) (by norm_num) 535 128 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(4998961629848311/50000000000000000000 : ℝ) ≤ ((232183148930006447/232250000000000000 : ℝ)+2*(564936145613/371600000000000 : ℝ)*(69/625 : ℝ))^(535/128 : ℝ) := by
    rw [show (232183148930006447/232250000000000000 : ℝ)+2*(564936145613/371600000000000 : ℝ)*(69/625 : ℝ)=(250011959222929/250000000000000 : ℝ) by norm_num, show 1+2*(4998961629848311/50000000000000000000 : ℝ)=(25004998961629848311/25000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(1680810081223623/5000000000000000000 : ℝ)+(4998961629848311/50000000000000000000 : ℝ) ≤ ((232183148930006447/232250000000000000 : ℝ)+(564936145613/371600000000000 : ℝ)*((3689/25000 : ℝ)+(69/625 : ℝ)))^(535/128 : ℝ) := by
    rw [show (232183148930006447/232250000000000000 : ℝ)+(564936145613/371600000000000 : ℝ)*((3689/25000 : ℝ)+(69/625 : ℝ))=(10001043305062773/10000000000000000 : ℝ) by norm_num, show 1+(1680810081223623/5000000000000000000 : ℝ)+(4998961629848311/50000000000000000000 : ℝ)=(50021807062442084541/50000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(1680810081223623/5000000000000000000 : ℝ) ≤ ((232183148930006447/232250000000000000 : ℝ)+2*(564936145613/371600000000000 : ℝ)*(3689/25000 : ℝ))^(535/128 : ℝ) := by
    rw [show (232183148930006447/232250000000000000 : ℝ)+2*(564936145613/371600000000000 : ℝ)*(3689/25000 : ℝ)=(5000804120604193/5000000000000000 : ℝ) by norm_num, show 1+2*(1680810081223623/5000000000000000000 : ℝ)=(2501680810081223623/2500000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (232183148930006447/232250000000000000 : ℝ)*(X 1 0+X 2 0)+(564936145613/371600000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (535/128 : ℝ)) (lo := (69/625 : ℝ)) (hi := (3689/25000 : ℝ)) (c := (232183148930006447/232250000000000000 : ℝ)) (alpha := (564936145613/371600000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (232183148930006447/232250000000000000 : ℝ)*(X 0 1+X 2 1)+(564936145613/371600000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (535/128 : ℝ)) (lo := (69/625 : ℝ)) (hi := (3689/25000 : ℝ)) (c := (232183148930006447/232250000000000000 : ℝ)) (alpha := (564936145613/371600000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (232183148930006447/232250000000000000 : ℝ)*(X 0 2+X 1 2)+(564936145613/371600000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (535/128 : ℝ)) (lo := (69/625 : ℝ)) (hi := (3689/25000 : ℝ)) (c := (232183148930006447/232250000000000000 : ℝ)) (alpha := (564936145613/371600000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-1031097387/5000000000 : ℝ)*X 0 0+(1353564561/2500000000 : ℝ)*X 0 1+(1310877549/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1321_s5_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((106989387/200000000 : ℝ)*X 1 0+(-1074609031/5000000000 : ℝ)*X 1 1+(2621755101/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1321_s5_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((1337367351/2500000000 : ℝ)*X 2 0+(5243510173/10000000000 : ℝ)*X 2 1+(-537304507/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1321_s5_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((2166053731/5000000000 : ℝ)*X 0 0+(4158124347/10000000000 : ℝ)*X 0 1+(4512944757/10000000000 : ℝ)*X 0 2+(2166053731/5000000000 : ℝ)*X 1 0+(4158124347/10000000000 : ℝ)*X 1 1+(4512944757/10000000000 : ℝ)*X 1 2+(2166053731/5000000000 : ℝ)*X 2 0+(4158124347/10000000000 : ℝ)*X 2 1+(4512944757/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1321_s5_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-2062207351/10000000000 : ℝ)*X 0 0+(5244123697/10000000000 : ℝ)*X 0 1+(1082728317/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1321_s5_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((165799907/312500000 : ℝ)*X 1 0+(-1979086627/10000000000 : ℝ)*X 1 1+(5413641543/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1321_s5_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((1061119393/2000000000 : ℝ)*X 2 0+(2706820799/5000000000 : ℝ)*X 2 1+(-247385829/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1321_s5_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4332133613/10000000000 : ℝ)*X 0 0+(4511669913/10000000000 : ℝ)*X 0 1+(4159405827/10000000000 : ℝ)*X 0 2+(4332133613/10000000000 : ℝ)*X 1 0+(4511669913/10000000000 : ℝ)*X 1 1+(4159405827/10000000000 : ℝ)*X 1 2+(4332133613/10000000000 : ℝ)*X 2 0+(4511669913/10000000000 : ℝ)*X 2 1+(4159405827/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1321_s5_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (109957748527041943615493991/11612500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (442663053/25000000000000 : ℝ)*(base19) + (1689382589/100000000000000 : ℝ)*(base23) + (37550431/50000000000000 : ℝ)*(lower2) + (226289819/100000000000000 : ℝ)*(upper3) + (43403503/25000000000000 : ℝ)*(upper5) + (4337508627778783/100000000000000 : ℝ)*(major0) + (4337508627778783/100000000000000 : ℝ)*(major1) + (4337508627778783/100000000000000 : ℝ)*(major2) + (2928309149252779/50000000000000 : ℝ)*(sp0) + (732081617119287/12500000000000 : ℝ)*(sp1) + (5856653018223919/100000000000000 : ℝ)*(sp2) + (2818343855424053/100000000000000 : ℝ)*(sp3) + (728182019/2000000000000 : ℝ)*(sp4) + (9188448289/50000000000000 : ℝ)*(sp7) + (2818362232320631/100000000000000 : ℝ)*(f.failure) + (1464163676901627/25000000000000 : ℝ)*(f.sum) + (78829690659339/18580000000000000000000000000 : ℝ)*base65 + (7913864420712719/5806250000000000000000000000000 : ℝ)*base67 + (22534194467575219/5806250000000000000000000000000 : ℝ)*base69 + (38572147642606469/5806250000000000000000000000000 : ℝ)*base71 + (43554155041761/18580000000000000000000000000 : ℝ)*base74 + (1834607379162719/5806250000000000000000000000000 : ℝ)*base75 + (36780067880081469/5806250000000000000000000000000 : ℝ)*base77 + (36788951349681469/5806250000000000000000000000000 : ℝ)*base79 + (671695549879/18580000000000000000000000000 : ℝ)*base81 + (1369971/625000000000000000000 : ℝ)*base90 + (1369971/625000000000000000000 : ℝ)*base92 + (1369971/625000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (22946513449161044861234403/11612500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (190751553/50000000000000 : ℝ)*(base19) + (93437529/25000000000000 : ℝ)*(base23) + (4255511/12500000000000 : ℝ)*(upper3) + (1755061/6250000000000 : ℝ)*(lower4) + (17644853/50000000000000 : ℝ)*(upper5) + (4368930178276189/100000000000000 : ℝ)*(major0) + (4368930178276189/100000000000000 : ℝ)*(major1) + (4368930178276189/100000000000000 : ℝ)*(major2) + (426695231/6250000000000 : ℝ)*(sp1) + (7422053141/100000000000000 : ℝ)*(sp2) + (2949540713902377/50000000000000 : ℝ)*(sp4) + (184346069349311/3125000000000 : ℝ)*(sp5) + (737384204000187/12500000000000 : ℝ)*(sp6) + (709694715720081/25000000000000 : ℝ)*(sp7) + (709694715720081/25000000000000 : ℝ)*(f.failure) + (2949540713902377/50000000000000 : ℝ)*(f.sum) + (47396083230783/18580000000000000000000000000 : ℝ)*base66 + (117211241651469027/5806250000000000000000000000000 : ℝ)*base67 + (40009044188019027/5806250000000000000000000000000 : ℝ)*base69 + (20440123560281527/5806250000000000000000000000000 : ℝ)*base71 + (147369457982377/18580000000000000000000000000 : ℝ)*base73 + (115294557151131527/5806250000000000000000000000000 : ℝ)*base75 + (76027273123256527/5806250000000000000000000000000 : ℝ)*base77 + (192789581075675277/5806250000000000000000000000000 : ℝ)*base79 + (47307578701383/18580000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base88 + (2704921/156250000000000000000 : ℝ)*base90 + (2704921/156250000000000000000 : ℝ)*base92 + (2704921/156250000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1321_s5 (p A d : ℝ) (hA : A ≤ 3) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (9618859/6250000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3689/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (69/625 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11089/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14703/100000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1321_s5 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1321_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (9618859/6250000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1619/10000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (9711/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11089/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14703/100000 : ℝ)*pair X i i := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1321_s3 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_w1321_s4 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_w1321_s5 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  exact h2
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (535/128 : ℝ) ≤ p) (hpb : p ≤ (4281/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (9618859/6250000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1619/10000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (9711/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11089/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14703/100000 : ℝ)*pair X i i := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1321_b1 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution

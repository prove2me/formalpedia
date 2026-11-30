-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1565_b1
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T00:25:22.428003+00:00
-- url     : https://prove2.me/submissions/66964bfd-2553-48fa-949b-f184bab1fd1c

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
theorem support_rectangle_w1565_s3_0 (p : ℝ) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-1792203471/10000000000 : ℝ)*x 0 + (5428197661/10000000000 : ℝ)*x 1 + (10191977/19531250 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1792203471/10000000000 : ℝ)^4627 ≤ (10994976638709/100000000000000 : ℝ)^3603 := by
    have hnat : (1792203471 : ℕ)^4627*100000000000000^3603 ≤ 10994976638709^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1792203471 10000000000 10994976638709 100000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5428197661/10000000000 : ℝ)^4627 ≤ (45629191375099/100000000000000 : ℝ)^3603 := by
    have hnat : (5428197661 : ℕ)^4627*100000000000000^3603 ≤ 45629191375099^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5428197661 10000000000 45629191375099 100000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (10191977/19531250 : ℝ)^4627 ≤ (43375831972693/100000000000000 : ℝ)^3603 := by
    have hnat : (10191977 : ℕ)^4627*100000000000000^3603 ≤ 43375831972693^3603*19531250^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      10191977 19531250 43375831972693 100000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4627/1024 : ℝ)) 4627 3603 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1792203471/10000000000 : ℝ), (5428197661/10000000000 : ℝ), (10191977/19531250 : ℝ)] ![(10994976638709/100000000000000 : ℝ), (45629191375099/100000000000000 : ℝ), (43375831972693/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1792203471/10000000000 : ℝ)|^4627 ≤ (10994976638709/100000000000000 : ℝ)^3603
        have hw : |(-1792203471/10000000000 : ℝ)|=(1792203471/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5428197661/10000000000 : ℝ)|^4627 ≤ (45629191375099/100000000000000 : ℝ)^3603
        have hw : |(5428197661/10000000000 : ℝ)|=(5428197661/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(10191977/19531250 : ℝ)|^4627 ≤ (43375831972693/100000000000000 : ℝ)^3603
        have hw : |(10191977/19531250 : ℝ)|=(10191977/19531250 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1565_s3_1 (p : ℝ) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (668620751/1250000000 : ℝ)*x 0 + (-3710229/19531250 : ℝ)*x 1 + (52182923/100000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (668620751/1250000000 : ℝ)^4627 ≤ (22387833268317/50000000000000 : ℝ)^3603 := by
    have hnat : (668620751 : ℕ)^4627*50000000000000^3603 ≤ 22387833268317^3603*1250000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      668620751 1250000000 22387833268317 50000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3710229/19531250 : ℝ)^4627 ≤ (2962125167017/25000000000000 : ℝ)^3603 := by
    have hnat : (3710229 : ℕ)^4627*25000000000000^3603 ≤ 2962125167017^3603*19531250^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3710229 19531250 2962125167017 25000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (52182923/100000000 : ℝ)^4627 ≤ (1355494774499/3125000000000 : ℝ)^3603 := by
    have hnat : (52182923 : ℕ)^4627*3125000000000^3603 ≤ 1355494774499^3603*100000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      52182923 100000000 1355494774499 3125000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4627/1024 : ℝ)) 4627 3603 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(668620751/1250000000 : ℝ), (-3710229/19531250 : ℝ), (52182923/100000000 : ℝ)] ![(22387833268317/50000000000000 : ℝ), (2962125167017/25000000000000 : ℝ), (1355494774499/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(668620751/1250000000 : ℝ)|^4627 ≤ (22387833268317/50000000000000 : ℝ)^3603
        have hw : |(668620751/1250000000 : ℝ)|=(668620751/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-3710229/19531250 : ℝ)|^4627 ≤ (2962125167017/25000000000000 : ℝ)^3603
        have hw : |(-3710229/19531250 : ℝ)|=(3710229/19531250 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(52182923/100000000 : ℝ)|^4627 ≤ (1355494774499/3125000000000 : ℝ)^3603
        have hw : |(52182923/100000000 : ℝ)|=(52182923/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1565_s3_2 (p : ℝ) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1337241397/2500000000 : ℝ)*x 0 + (5218292537/10000000000 : ℝ)*x 1 + (-237454687/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1337241397/2500000000 : ℝ)^4627 ≤ (11193915505411/25000000000000 : ℝ)^3603 := by
    have hnat : (1337241397 : ℕ)^4627*25000000000000^3603 ≤ 11193915505411^3603*2500000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1337241397 2500000000 11193915505411 25000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5218292537/10000000000 : ℝ)^4627 ≤ (21687917656933/50000000000000 : ℝ)^3603 := by
    have hnat : (5218292537 : ℕ)^4627*50000000000000^3603 ≤ 21687917656933^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5218292537 10000000000 21687917656933 50000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (237454687/1250000000 : ℝ)^4627 ≤ (11848502654527/100000000000000 : ℝ)^3603 := by
    have hnat : (237454687 : ℕ)^4627*100000000000000^3603 ≤ 11848502654527^3603*1250000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      237454687 1250000000 11848502654527 100000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4627/1024 : ℝ)) 4627 3603 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1337241397/2500000000 : ℝ), (5218292537/10000000000 : ℝ), (-237454687/1250000000 : ℝ)] ![(11193915505411/25000000000000 : ℝ), (21687917656933/50000000000000 : ℝ), (11848502654527/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1337241397/2500000000 : ℝ)|^4627 ≤ (11193915505411/25000000000000 : ℝ)^3603
        have hw : |(1337241397/2500000000 : ℝ)|=(1337241397/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5218292537/10000000000 : ℝ)|^4627 ≤ (21687917656933/50000000000000 : ℝ)^3603
        have hw : |(5218292537/10000000000 : ℝ)|=(5218292537/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-237454687/1250000000 : ℝ)|^4627 ≤ (11848502654527/100000000000000 : ℝ)^3603
        have hw : |(-237454687/1250000000 : ℝ)|=(237454687/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1565_s3_3 (p : ℝ) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4245545879/10000000000 : ℝ)*x 0 + (4004479181/10000000000 : ℝ)*x 1 + (2249143229/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4245545879/10000000000 : ℝ)^4627 ≤ (1664023383463/5000000000000 : ℝ)^3603 := by
    have hnat : (4245545879 : ℕ)^4627*5000000000000^3603 ≤ 1664023383463^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4245545879 10000000000 1664023383463 5000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4004479181/10000000000 : ℝ)^4627 ≤ (3087355230517/10000000000000 : ℝ)^3603 := by
    have hnat : (4004479181 : ℕ)^4627*10000000000000^3603 ≤ 3087355230517^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4004479181 10000000000 3087355230517 10000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2249143229/5000000000 : ℝ)^4627 ≤ (35845980012047/100000000000000 : ℝ)^3603 := by
    have hnat : (2249143229 : ℕ)^4627*100000000000000^3603 ≤ 35845980012047^3603*5000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2249143229 5000000000 35845980012047 100000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4627/1024 : ℝ)) 4627 3603 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4245545879/10000000000 : ℝ), (4004479181/10000000000 : ℝ), (2249143229/5000000000 : ℝ)] ![(1664023383463/5000000000000 : ℝ), (3087355230517/10000000000000 : ℝ), (35845980012047/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4245545879/10000000000 : ℝ)|^4627 ≤ (1664023383463/5000000000000 : ℝ)^3603
        have hw : |(4245545879/10000000000 : ℝ)|=(4245545879/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4004479181/10000000000 : ℝ)|^4627 ≤ (3087355230517/10000000000000 : ℝ)^3603
        have hw : |(4004479181/10000000000 : ℝ)|=(4004479181/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2249143229/5000000000 : ℝ)|^4627 ≤ (35845980012047/100000000000000 : ℝ)^3603
        have hw : |(2249143229/5000000000 : ℝ)|=(2249143229/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1565_s3_4 (p : ℝ) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-112014489/625000000 : ℝ)*x 0 + (5219402259/10000000000 : ℝ)*x 1 + (5427079239/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (112014489/625000000 : ℝ)^4627 ≤ (10995200017651/100000000000000 : ℝ)^3603 := by
    have hnat : (112014489 : ℕ)^4627*100000000000000^3603 ≤ 10995200017651^3603*625000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      112014489 625000000 10995200017651 100000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5219402259/10000000000 : ℝ)^4627 ≤ (21693840796833/50000000000000 : ℝ)^3603 := by
    have hnat : (5219402259 : ℕ)^4627*50000000000000^3603 ≤ 21693840796833^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5219402259 10000000000 21693840796833 50000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5427079239/10000000000 : ℝ)^4627 ≤ (11404279592799/25000000000000 : ℝ)^3603 := by
    have hnat : (5427079239 : ℕ)^4627*25000000000000^3603 ≤ 11404279592799^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5427079239 10000000000 11404279592799 25000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4627/1024 : ℝ)) 4627 3603 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-112014489/625000000 : ℝ), (5219402259/10000000000 : ℝ), (5427079239/10000000000 : ℝ)] ![(10995200017651/100000000000000 : ℝ), (21693840796833/50000000000000 : ℝ), (11404279592799/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-112014489/625000000 : ℝ)|^4627 ≤ (10995200017651/100000000000000 : ℝ)^3603
        have hw : |(-112014489/625000000 : ℝ)|=(112014489/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5219402259/10000000000 : ℝ)|^4627 ≤ (21693840796833/50000000000000 : ℝ)^3603
        have hw : |(5219402259/10000000000 : ℝ)|=(5219402259/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5427079239/10000000000 : ℝ)|^4627 ≤ (11404279592799/25000000000000 : ℝ)^3603
        have hw : |(5427079239/10000000000 : ℝ)|=(5427079239/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1565_s3_5 (p : ℝ) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1323366069/2500000000 : ℝ)*x 0 + (-1690850467/10000000000 : ℝ)*x 1 + (2713539629/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1323366069/2500000000 : ℝ)^4627 ≤ (22089953115363/50000000000000 : ℝ)^3603 := by
    have hnat : (1323366069 : ℕ)^4627*50000000000000^3603 ≤ 22089953115363^3603*2500000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1323366069 2500000000 22089953115363 50000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1690850467/10000000000 : ℝ)^4627 ≤ (10202975176927/100000000000000 : ℝ)^3603 := by
    have hnat : (1690850467 : ℕ)^4627*100000000000000^3603 ≤ 10202975176927^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1690850467 10000000000 10202975176927 100000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2713539629/5000000000 : ℝ)^4627 ≤ (45617118576289/100000000000000 : ℝ)^3603 := by
    have hnat : (2713539629 : ℕ)^4627*100000000000000^3603 ≤ 45617118576289^3603*5000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2713539629 5000000000 45617118576289 100000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4627/1024 : ℝ)) 4627 3603 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1323366069/2500000000 : ℝ), (-1690850467/10000000000 : ℝ), (2713539629/5000000000 : ℝ)] ![(22089953115363/50000000000000 : ℝ), (10202975176927/100000000000000 : ℝ), (45617118576289/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1323366069/2500000000 : ℝ)|^4627 ≤ (22089953115363/50000000000000 : ℝ)^3603
        have hw : |(1323366069/2500000000 : ℝ)|=(1323366069/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1690850467/10000000000 : ℝ)|^4627 ≤ (10202975176927/100000000000000 : ℝ)^3603
        have hw : |(-1690850467/10000000000 : ℝ)|=(1690850467/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2713539629/5000000000 : ℝ)|^4627 ≤ (45617118576289/100000000000000 : ℝ)^3603
        have hw : |(2713539629/5000000000 : ℝ)|=(2713539629/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1565_s3_6 (p : ℝ) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5293464271/10000000000 : ℝ)*x 0 + (2713539637/5000000000 : ℝ)*x 1 + (-422712613/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5293464271/10000000000 : ℝ)^4627 ≤ (8835981235427/20000000000000 : ℝ)^3603 := by
    have hnat : (5293464271 : ℕ)^4627*20000000000000^3603 ≤ 8835981235427^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5293464271 10000000000 8835981235427 20000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2713539637/5000000000 : ℝ)^4627 ≤ (22808559374499/50000000000000 : ℝ)^3603 := by
    have hnat : (2713539637 : ℕ)^4627*50000000000000^3603 ≤ 22808559374499^3603*5000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2713539637 5000000000 22808559374499 50000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (422712613/2500000000 : ℝ)^4627 ≤ (10202975060689/100000000000000 : ℝ)^3603 := by
    have hnat : (422712613 : ℕ)^4627*100000000000000^3603 ≤ 10202975060689^3603*2500000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      422712613 2500000000 10202975060689 100000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4627/1024 : ℝ)) 4627 3603 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5293464271/10000000000 : ℝ), (2713539637/5000000000 : ℝ), (-422712613/2500000000 : ℝ)] ![(8835981235427/20000000000000 : ℝ), (22808559374499/50000000000000 : ℝ), (10202975060689/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5293464271/10000000000 : ℝ)|^4627 ≤ (8835981235427/20000000000000 : ℝ)^3603
        have hw : |(5293464271/10000000000 : ℝ)|=(5293464271/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2713539637/5000000000 : ℝ)|^4627 ≤ (22808559374499/50000000000000 : ℝ)^3603
        have hw : |(2713539637/5000000000 : ℝ)|=(2713539637/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-422712613/2500000000 : ℝ)|^4627 ≤ (10202975060689/100000000000000 : ℝ)^3603
        have hw : |(-422712613/2500000000 : ℝ)|=(422712613/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1565_s3_7 (p : ℝ) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4245612147/10000000000 : ℝ)*x 0 + (4495675353/10000000000 : ℝ)*x 1 + (2003555087/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4245612147/10000000000 : ℝ)^4627 ≤ (33281134776949/100000000000000 : ℝ)^3603 := by
    have hnat : (4245612147 : ℕ)^4627*100000000000000^3603 ≤ 33281134776949^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4245612147 10000000000 33281134776949 100000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4495675353/10000000000 : ℝ)^4627 ≤ (7163852240631/20000000000000 : ℝ)^3603 := by
    have hnat : (4495675353 : ℕ)^4627*20000000000000^3603 ≤ 7163852240631^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4495675353 10000000000 7163852240631 20000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2003555087/5000000000 : ℝ)^4627 ≤ (30899604002943/100000000000000 : ℝ)^3603 := by
    have hnat : (2003555087 : ℕ)^4627*100000000000000^3603 ≤ 30899604002943^3603*5000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2003555087 5000000000 30899604002943 100000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4627/1024 : ℝ)) 4627 3603 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4245612147/10000000000 : ℝ), (4495675353/10000000000 : ℝ), (2003555087/5000000000 : ℝ)] ![(33281134776949/100000000000000 : ℝ), (7163852240631/20000000000000 : ℝ), (30899604002943/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4245612147/10000000000 : ℝ)|^4627 ≤ (33281134776949/100000000000000 : ℝ)^3603
        have hw : |(4245612147/10000000000 : ℝ)|=(4245612147/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4495675353/10000000000 : ℝ)|^4627 ≤ (7163852240631/20000000000000 : ℝ)^3603
        have hw : |(4495675353/10000000000 : ℝ)|=(4495675353/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2003555087/5000000000 : ℝ)|^4627 ≤ (30899604002943/100000000000000 : ℝ)^3603
        have hw : |(2003555087/5000000000 : ℝ)|=(2003555087/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1565_s3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (83813091/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (633/4000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10791/100000 : ℝ)*pair X i i ≤ pair X i h) :
    (11071/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (7761/50000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (633/4000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (10791/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (633/4000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (10791/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (633/4000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (10791/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (633/4000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (10791/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (633/4000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (10791/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (633/4000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (10791/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (10791/100000 : ℝ) ^ (4625/1024 : ℝ) ≤ (4292644562029981/100000000000000000000 : ℝ) := by
    have hpowers : (10791/100000 : ℝ)^4625 ≤ (4292644562029981/100000000000000000000 : ℝ)^1024 := by
      have hnat : (10791 : ℕ)^4625*100000000000000000000^1024 ≤ 4292644562029981^1024*100000^4625 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10791 100000 4292644562029981 100000000000000000000 4625 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (10791/100000 : ℝ)) (X := (4292644562029981/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4625 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (633/4000 : ℝ) ^ (4625/1024 : ℝ) ≤ (24196613577317723/100000000000000000000 : ℝ) := by
    have hpowers : (633/4000 : ℝ)^4625 ≤ (24196613577317723/100000000000000000000 : ℝ)^1024 := by
      have hnat : (633 : ℕ)^4625*100000000000000000000^1024 ≤ 24196613577317723^1024*4000^4625 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        633 4000 24196613577317723 100000000000000000000 4625 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (633/4000 : ℝ)) (X := (24196613577317723/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4625 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (50004292644562029981/50000000000000000000 : ℝ) ≤ (10000190076589219/10000000000000000 : ℝ) ^ (4625/1024 : ℝ) := by
    have hpowers : (50004292644562029981/50000000000000000000 : ℝ)^1024 ≤ (10000190076589219/10000000000000000 : ℝ)^4625 := by
      have hnat : (50004292644562029981 : ℕ)^1024*10000000000000000^4625 ≤ 10000190076589219^4625*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50004292644562029981 50000000000000000000 10000190076589219 10000000000000000 1024 4625 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000190076589219/10000000000000000 : ℝ)) (X := (50004292644562029981/50000000000000000000 : ℝ)) (by norm_num) 4625 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (12503561157267418463/12500000000000000000 : ℝ) ≤ (156259854650461/156250000000000 : ℝ) ^ (4625/1024 : ℝ) := by
    have hpowers : (12503561157267418463/12500000000000000000 : ℝ)^1024 ≤ (156259854650461/156250000000000 : ℝ)^4625 := by
      have hnat : (12503561157267418463 : ℕ)^1024*156250000000000^4625 ≤ 156259854650461^4625*12500000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12503561157267418463 12500000000000000000 156259854650461 156250000000000 1024 4625 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (156259854650461/156250000000000 : ℝ)) (X := (12503561157267418463/12500000000000000000 : ℝ)) (by norm_num) 4625 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (50024196613577317723/50000000000000000000 : ℝ) ≤ (10001071318669789/10000000000000000 : ℝ) ^ (4625/1024 : ℝ) := by
    have hpowers : (50024196613577317723/50000000000000000000 : ℝ)^1024 ≤ (10001071318669789/10000000000000000 : ℝ)^4625 := by
      have hnat : (50024196613577317723 : ℕ)^1024*10000000000000000^4625 ≤ 10001071318669789^4625*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50024196613577317723 50000000000000000000 10001071318669789 10000000000000000 1024 4625 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001071318669789/10000000000000000 : ℝ)) (X := (50024196613577317723/50000000000000000000 : ℝ)) (by norm_num) 4625 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(4292644562029981/100000000000000000000 : ℝ) ≤ ((2097143640094112399/2097500000000000000 : ℝ)+2*(29374736019/33560000000000 : ℝ)*(10791/100000 : ℝ))^(4625/1024 : ℝ) := by
    rw [show (2097143640094112399/2097500000000000000 : ℝ)+2*(29374736019/33560000000000 : ℝ)*(10791/100000 : ℝ)=(10000190076589219/10000000000000000 : ℝ) by norm_num, show 1+2*(4292644562029981/100000000000000000000 : ℝ)=(50004292644562029981/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(24196613577317723/100000000000000000000 : ℝ)+(4292644562029981/100000000000000000000 : ℝ) ≤ ((2097143640094112399/2097500000000000000 : ℝ)+(29374736019/33560000000000 : ℝ)*((633/4000 : ℝ)+(10791/100000 : ℝ)))^(4625/1024 : ℝ) := by
    rw [show (2097143640094112399/2097500000000000000 : ℝ)+(29374736019/33560000000000 : ℝ)*((633/4000 : ℝ)+(10791/100000 : ℝ))=(156259854650461/156250000000000 : ℝ) by norm_num, show 1+(24196613577317723/100000000000000000000 : ℝ)+(4292644562029981/100000000000000000000 : ℝ)=(12503561157267418463/12500000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(24196613577317723/100000000000000000000 : ℝ) ≤ ((2097143640094112399/2097500000000000000 : ℝ)+2*(29374736019/33560000000000 : ℝ)*(633/4000 : ℝ))^(4625/1024 : ℝ) := by
    rw [show (2097143640094112399/2097500000000000000 : ℝ)+2*(29374736019/33560000000000 : ℝ)*(633/4000 : ℝ)=(10001071318669789/10000000000000000 : ℝ) by norm_num, show 1+2*(24196613577317723/100000000000000000000 : ℝ)=(50024196613577317723/50000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (2097143640094112399/2097500000000000000 : ℝ)*(X 1 0+X 2 0)+(29374736019/33560000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4625/1024 : ℝ)) (lo := (10791/100000 : ℝ)) (hi := (633/4000 : ℝ)) (c := (2097143640094112399/2097500000000000000 : ℝ)) (alpha := (29374736019/33560000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (2097143640094112399/2097500000000000000 : ℝ)*(X 0 1+X 2 1)+(29374736019/33560000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4625/1024 : ℝ)) (lo := (10791/100000 : ℝ)) (hi := (633/4000 : ℝ)) (c := (2097143640094112399/2097500000000000000 : ℝ)) (alpha := (29374736019/33560000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (2097143640094112399/2097500000000000000 : ℝ)*(X 0 2+X 1 2)+(29374736019/33560000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4625/1024 : ℝ)) (lo := (10791/100000 : ℝ)) (hi := (633/4000 : ℝ)) (c := (2097143640094112399/2097500000000000000 : ℝ)) (alpha := (29374736019/33560000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-1792203471/10000000000 : ℝ)*X 0 0+(5428197661/10000000000 : ℝ)*X 0 1+(10191977/19531250 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1565_s3_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((668620751/1250000000 : ℝ)*X 1 0+(-3710229/19531250 : ℝ)*X 1 1+(52182923/100000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1565_s3_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((1337241397/2500000000 : ℝ)*X 2 0+(5218292537/10000000000 : ℝ)*X 2 1+(-237454687/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1565_s3_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((4245545879/10000000000 : ℝ)*X 0 0+(4004479181/10000000000 : ℝ)*X 0 1+(2249143229/5000000000 : ℝ)*X 0 2+(4245545879/10000000000 : ℝ)*X 1 0+(4004479181/10000000000 : ℝ)*X 1 1+(2249143229/5000000000 : ℝ)*X 1 2+(4245545879/10000000000 : ℝ)*X 2 0+(4004479181/10000000000 : ℝ)*X 2 1+(2249143229/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1565_s3_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-112014489/625000000 : ℝ)*X 0 0+(5219402259/10000000000 : ℝ)*X 0 1+(5427079239/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1565_s3_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((1323366069/2500000000 : ℝ)*X 1 0+(-1690850467/10000000000 : ℝ)*X 1 1+(2713539629/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1565_s3_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5293464271/10000000000 : ℝ)*X 2 0+(2713539637/5000000000 : ℝ)*X 2 1+(-422712613/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1565_s3_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4245612147/10000000000 : ℝ)*X 0 0+(4495675353/10000000000 : ℝ)*X 0 1+(2003555087/5000000000 : ℝ)*X 0 2+(4245612147/10000000000 : ℝ)*X 1 0+(4495675353/10000000000 : ℝ)*X 1 1+(2003555087/5000000000 : ℝ)*X 1 2+(4245612147/10000000000 : ℝ)*X 2 0+(4495675353/10000000000 : ℝ)*X 2 1+(2003555087/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1565_s3_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (129281382010520810790388407/26218750000000000000000000000000 : ℝ) := by norm_num
    linear_combination (46828003/5000000000000 : ℝ)*(base19) + (138419349/20000000000000 : ℝ)*(base23) + (863647/2500000000000 : ℝ)*(lower2) + (8366197/4000000000000 : ℝ)*(upper3) + (103874867/100000000000000 : ℝ)*(lower4) + (1697295528791319/50000000000000 : ℝ)*(major0) + (1697295528791319/50000000000000 : ℝ)*(major1) + (1697295528791319/50000000000000 : ℝ)*(major2) + (4764072814123553/100000000000000 : ℝ)*(sp0) + (4764085043505487/100000000000000 : ℝ)*(sp1) + (2382042643984401/50000000000000 : ℝ)*(sp2) + (2025088262217041/100000000000000 : ℝ)*(sp3) + (6582970997/50000000000000 : ℝ)*(sp4) + (3854260089/50000000000000 : ℝ)*(sp7) + (101254798536861/5000000000000 : ℝ)*(f.failure) + (4764085980065547/100000000000000 : ℝ)*(f.sum) + (1644466459507/839000000000000000000000000 : ℝ)*base65 + (195789970002026781/104875000000000000000000000000000 : ℝ)*base67 + (709848840576276781/104875000000000000000000000000000 : ℝ)*base69 + (370968779200401781/104875000000000000000000000000000 : ℝ)*base71 + (103623704659/41950000000000000000000000 : ℝ)*base73 + (48188725524026781/104875000000000000000000000000000 : ℝ)*base75 + (802697799739598219/104875000000000000000000000000000 : ℝ)*base78 + (800424113901781/104875000000000000000000000000000 : ℝ)*base79 + (3708771196299/839000000000000000000000000 : ℝ)*base81 + (2847351/250000000000000000000 : ℝ)*base89 + (2847351/250000000000000000000 : ℝ)*base91 + (2847351/250000000000000000000 : ℝ)*base93 + (1/100000000000000 : ℝ)*base96 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (1025183000652121967766937821/104875000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (1590438287/100000000000000 : ℝ)*(base19) + (177327311/10000000000000 : ℝ)*(base23) + (20600133/10000000000000 : ℝ)*(upper3) + (79868779/100000000000000 : ℝ)*(lower4) + (176839747/100000000000000 : ℝ)*(upper5) + (3430988948215593/100000000000000 : ℝ)*(major0) + (3430988948215593/100000000000000 : ℝ)*(major1) + (3430988948215593/100000000000000 : ℝ)*(major2) + (12702956129/50000000000000 : ℝ)*(sp1) + (28887418647/100000000000000 : ℝ)*(sp2) + (4815167873392247/100000000000000 : ℝ)*(sp4) + (2407570438520851/50000000000000 : ℝ)*(sp5) + (481513721270049/10000000000000 : ℝ)*(sp6) + (1023404848598053/50000000000000 : ℝ)*(sp7) + (1023404848598053/50000000000000 : ℝ)*(f.failure) + (4815167873392247/100000000000000 : ℝ)*(f.sum) + (735400647131/335600000000000000000000000 : ℝ)*base65 + (967333758480875107/209750000000000000000000000000000 : ℝ)*base67 + (585399574307624893/209750000000000000000000000000000 : ℝ)*base70 + (214565962487374893/209750000000000000000000000000000 : ℝ)*base72 + (4912710045467/1678000000000000000000000000 : ℝ)*base73 + (2450737866883125107/209750000000000000000000000000000 : ℝ)*base75 + (596300141484874893/209750000000000000000000000000000 : ℝ)*base78 + (647425720047624893/209750000000000000000000000000000 : ℝ)*base80 + (6242396436989/1678000000000000000000000000 : ℝ)*base82 + (13511823/2500000000000000000000 : ℝ)*base89 + (13511823/2500000000000000000000 : ℝ)*base91 + (13511823/2500000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1565_s3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (83813091/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (633/4000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10791/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11071/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (7761/50000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1565_s3 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1565_s4_0 (p : ℝ) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-448110241/2500000000 : ℝ)*x 0 + (5426601003/10000000000 : ℝ)*x 1 + (1304932867/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (448110241/2500000000 : ℝ)^4627 ≤ (274921193923/2500000000000 : ℝ)^3603 := by
    have hnat : (448110241 : ℕ)^4627*2500000000000^3603 ≤ 274921193923^3603*2500000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      448110241 2500000000 274921193923 2500000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5426601003/10000000000 : ℝ)^4627 ≤ (45611956184003/100000000000000 : ℝ)^3603 := by
    have hnat : (5426601003 : ℕ)^4627*100000000000000^3603 ≤ 45611956184003^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5426601003 10000000000 45611956184003 100000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1304932867/2500000000 : ℝ)^4627 ≤ (43391196036671/100000000000000 : ℝ)^3603 := by
    have hnat : (1304932867 : ℕ)^4627*100000000000000^3603 ≤ 43391196036671^3603*2500000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1304932867 2500000000 43391196036671 100000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4627/1024 : ℝ)) 4627 3603 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-448110241/2500000000 : ℝ), (5426601003/10000000000 : ℝ), (1304932867/2500000000 : ℝ)] ![(274921193923/2500000000000 : ℝ), (45611956184003/100000000000000 : ℝ), (43391196036671/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-448110241/2500000000 : ℝ)|^4627 ≤ (274921193923/2500000000000 : ℝ)^3603
        have hw : |(-448110241/2500000000 : ℝ)|=(448110241/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5426601003/10000000000 : ℝ)|^4627 ≤ (45611956184003/100000000000000 : ℝ)^3603
        have hw : |(5426601003/10000000000 : ℝ)|=(5426601003/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1304932867/2500000000 : ℝ)|^4627 ≤ (43391196036671/100000000000000 : ℝ)^3603
        have hw : |(1304932867/2500000000 : ℝ)|=(1304932867/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1565_s4_1 (p : ℝ) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5348543733/10000000000 : ℝ)*x 0 + (-949142909/5000000000 : ℝ)*x 1 + (5219731457/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5348543733/10000000000 : ℝ)^4627 ≤ (22385563570909/50000000000000 : ℝ)^3603 := by
    have hnat : (5348543733 : ℕ)^4627*50000000000000^3603 ≤ 22385563570909^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5348543733 10000000000 22385563570909 50000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (949142909/5000000000 : ℝ)^4627 ≤ (11837676921897/100000000000000 : ℝ)^3603 := by
    have hnat : (949142909 : ℕ)^4627*100000000000000^3603 ≤ 11837676921897^3603*5000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      949142909 5000000000 11837676921897 100000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5219731457/10000000000 : ℝ)^4627 ≤ (43391195919241/100000000000000 : ℝ)^3603 := by
    have hnat : (5219731457 : ℕ)^4627*100000000000000^3603 ≤ 43391195919241^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5219731457 10000000000 43391195919241 100000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4627/1024 : ℝ)) 4627 3603 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5348543733/10000000000 : ℝ), (-949142909/5000000000 : ℝ), (5219731457/10000000000 : ℝ)] ![(22385563570909/50000000000000 : ℝ), (11837676921897/100000000000000 : ℝ), (43391195919241/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5348543733/10000000000 : ℝ)|^4627 ≤ (22385563570909/50000000000000 : ℝ)^3603
        have hw : |(5348543733/10000000000 : ℝ)|=(5348543733/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-949142909/5000000000 : ℝ)|^4627 ≤ (11837676921897/100000000000000 : ℝ)^3603
        have hw : |(-949142909/5000000000 : ℝ)|=(949142909/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5219731457/10000000000 : ℝ)|^4627 ≤ (43391195919241/100000000000000 : ℝ)^3603
        have hw : |(5219731457/10000000000 : ℝ)|=(5219731457/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1565_s4_2 (p : ℝ) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5348543713/10000000000 : ℝ)*x 0 + (1304932887/2500000000 : ℝ)*x 1 + (-474571431/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5348543713/10000000000 : ℝ)^4627 ≤ (5596390865853/12500000000000 : ℝ)^3603 := by
    have hnat : (5348543713 : ℕ)^4627*12500000000000^3603 ≤ 5596390865853^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5348543713 10000000000 5596390865853 12500000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1304932887/2500000000 : ℝ)^4627 ≤ (5423899611339/12500000000000 : ℝ)^3603 := by
    have hnat : (1304932887 : ℕ)^4627*12500000000000^3603 ≤ 5423899611339^3603*2500000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1304932887 2500000000 5423899611339 12500000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (474571431/2500000000 : ℝ)^4627 ≤ (11837676169117/100000000000000 : ℝ)^3603 := by
    have hnat : (474571431 : ℕ)^4627*100000000000000^3603 ≤ 11837676169117^3603*2500000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      474571431 2500000000 11837676169117 100000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4627/1024 : ℝ)) 4627 3603 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5348543713/10000000000 : ℝ), (1304932887/2500000000 : ℝ), (-474571431/2500000000 : ℝ)] ![(5596390865853/12500000000000 : ℝ), (5423899611339/12500000000000 : ℝ), (11837676169117/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5348543713/10000000000 : ℝ)|^4627 ≤ (5596390865853/12500000000000 : ℝ)^3603
        have hw : |(5348543713/10000000000 : ℝ)|=(5348543713/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1304932887/2500000000 : ℝ)|^4627 ≤ (5423899611339/12500000000000 : ℝ)^3603
        have hw : |(1304932887/2500000000 : ℝ)|=(1304932887/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-474571431/2500000000 : ℝ)|^4627 ≤ (11837676169117/100000000000000 : ℝ)^3603
        have hw : |(-474571431/2500000000 : ℝ)|=(474571431/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1565_s4_3 (p : ℝ) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (132678009/312500000 : ℝ)*x 0 + (4008033647/10000000000 : ℝ)*x 1 + (561837343/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (132678009/312500000 : ℝ)^4627 ≤ (6656396362617/20000000000000 : ℝ)^3603 := by
    have hnat : (132678009 : ℕ)^4627*20000000000000^3603 ≤ 6656396362617^3603*312500000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      132678009 312500000 6656396362617 20000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4008033647/10000000000 : ℝ)^4627 ≤ (7727187311707/25000000000000 : ℝ)^3603 := by
    have hnat : (4008033647 : ℕ)^4627*25000000000000^3603 ≤ 7727187311707^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4008033647 10000000000 7727187311707 25000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (561837343/1250000000 : ℝ)^4627 ≤ (35809268931459/100000000000000 : ℝ)^3603 := by
    have hnat : (561837343 : ℕ)^4627*100000000000000^3603 ≤ 35809268931459^3603*1250000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      561837343 1250000000 35809268931459 100000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4627/1024 : ℝ)) 4627 3603 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(132678009/312500000 : ℝ), (4008033647/10000000000 : ℝ), (561837343/1250000000 : ℝ)] ![(6656396362617/20000000000000 : ℝ), (7727187311707/25000000000000 : ℝ), (35809268931459/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(132678009/312500000 : ℝ)|^4627 ≤ (6656396362617/20000000000000 : ℝ)^3603
        have hw : |(132678009/312500000 : ℝ)|=(132678009/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4008033647/10000000000 : ℝ)|^4627 ≤ (7727187311707/25000000000000 : ℝ)^3603
        have hw : |(4008033647/10000000000 : ℝ)|=(4008033647/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(561837343/1250000000 : ℝ)|^4627 ≤ (35809268931459/100000000000000 : ℝ)^3603
        have hw : |(561837343/1250000000 : ℝ)|=(561837343/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1565_s4_4 (p : ℝ) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-17924681/100000000 : ℝ)*x 0 + (5220809669/10000000000 : ℝ)*x 1 + (2712757389/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (17924681/100000000 : ℝ)^4627 ≤ (2199412311153/20000000000000 : ℝ)^3603 := by
    have hnat : (17924681 : ℕ)^4627*20000000000000^3603 ≤ 2199412311153^3603*100000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      17924681 100000000 2199412311153 20000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5220809669/10000000000 : ℝ)^4627 ≤ (1356334585057/3125000000000 : ℝ)^3603 := by
    have hnat : (5220809669 : ℕ)^4627*3125000000000^3603 ≤ 1356334585057^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5220809669 10000000000 1356334585057 3125000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2712757389/5000000000 : ℝ)^4627 ≤ (45600231706839/100000000000000 : ℝ)^3603 := by
    have hnat : (2712757389 : ℕ)^4627*100000000000000^3603 ≤ 45600231706839^3603*5000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2712757389 5000000000 45600231706839 100000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4627/1024 : ℝ)) 4627 3603 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-17924681/100000000 : ℝ), (5220809669/10000000000 : ℝ), (2712757389/5000000000 : ℝ)] ![(2199412311153/20000000000000 : ℝ), (1356334585057/3125000000000 : ℝ), (45600231706839/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-17924681/100000000 : ℝ)|^4627 ≤ (2199412311153/20000000000000 : ℝ)^3603
        have hw : |(-17924681/100000000 : ℝ)|=(17924681/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5220809669/10000000000 : ℝ)|^4627 ≤ (1356334585057/3125000000000 : ℝ)^3603
        have hw : |(5220809669/10000000000 : ℝ)|=(5220809669/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2712757389/5000000000 : ℝ)|^4627 ≤ (45600231706839/100000000000000 : ℝ)^3603
        have hw : |(2712757389/5000000000 : ℝ)|=(2712757389/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1565_s4_5 (p : ℝ) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5293845117/10000000000 : ℝ)*x 0 + (-1692502833/10000000000 : ℝ)*x 1 + (108510293/200000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5293845117/10000000000 : ℝ)^4627 ≤ (8836797637079/20000000000000 : ℝ)^3603 := by
    have hnat : (5293845117 : ℕ)^4627*20000000000000^3603 ≤ 8836797637079^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5293845117 10000000000 8836797637079 20000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1692502833/10000000000 : ℝ)^4627 ≤ (5107890734577/50000000000000 : ℝ)^3603 := by
    have hnat : (1692502833 : ℕ)^4627*50000000000000^3603 ≤ 5107890734577^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1692502833 10000000000 5107890734577 50000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (108510293/200000000 : ℝ)^4627 ≤ (22800115162637/50000000000000 : ℝ)^3603 := by
    have hnat : (108510293 : ℕ)^4627*50000000000000^3603 ≤ 22800115162637^3603*200000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      108510293 200000000 22800115162637 50000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4627/1024 : ℝ)) 4627 3603 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5293845117/10000000000 : ℝ), (-1692502833/10000000000 : ℝ), (108510293/200000000 : ℝ)] ![(8836797637079/20000000000000 : ℝ), (5107890734577/50000000000000 : ℝ), (22800115162637/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5293845117/10000000000 : ℝ)|^4627 ≤ (8836797637079/20000000000000 : ℝ)^3603
        have hw : |(5293845117/10000000000 : ℝ)|=(5293845117/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1692502833/10000000000 : ℝ)|^4627 ≤ (5107890734577/50000000000000 : ℝ)^3603
        have hw : |(-1692502833/10000000000 : ℝ)|=(1692502833/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(108510293/200000000 : ℝ)|^4627 ≤ (22800115162637/50000000000000 : ℝ)^3603
        have hw : |(108510293/200000000 : ℝ)|=(108510293/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1565_s4_6 (p : ℝ) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5293844699/10000000000 : ℝ)*x 0 + (2712757469/5000000000 : ℝ)*x 1 + (-1692503011/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5293844699/10000000000 : ℝ)^4627 ≤ (22091991852557/50000000000000 : ℝ)^3603 := by
    have hnat : (5293844699 : ℕ)^4627*50000000000000^3603 ≤ 22091991852557^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5293844699 10000000000 22091991852557 50000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2712757469/5000000000 : ℝ)^4627 ≤ (9120046686759/20000000000000 : ℝ)^3603 := by
    have hnat : (2712757469 : ℕ)^4627*20000000000000^3603 ≤ 9120046686759^3603*5000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2712757469 5000000000 9120046686759 20000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1692503011/10000000000 : ℝ)^4627 ≤ (5107891424447/50000000000000 : ℝ)^3603 := by
    have hnat : (1692503011 : ℕ)^4627*50000000000000^3603 ≤ 5107891424447^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1692503011 10000000000 5107891424447 50000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4627/1024 : ℝ)) 4627 3603 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5293844699/10000000000 : ℝ), (2712757469/5000000000 : ℝ), (-1692503011/10000000000 : ℝ)] ![(22091991852557/50000000000000 : ℝ), (9120046686759/20000000000000 : ℝ), (5107891424447/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5293844699/10000000000 : ℝ)|^4627 ≤ (22091991852557/50000000000000 : ℝ)^3603
        have hw : |(5293844699/10000000000 : ℝ)|=(5293844699/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2712757469/5000000000 : ℝ)|^4627 ≤ (9120046686759/20000000000000 : ℝ)^3603
        have hw : |(2712757469/5000000000 : ℝ)|=(2712757469/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1692503011/10000000000 : ℝ)|^4627 ≤ (5107891424447/50000000000000 : ℝ)^3603
        have hw : |(-1692503011/10000000000 : ℝ)|=(1692503011/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1565_s4_7 (p : ℝ) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4245759803/10000000000 : ℝ)*x 0 + (561520381/1250000000 : ℝ)*x 1 + (1002647071/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4245759803/10000000000 : ℝ)^4627 ≤ (8320655303303/25000000000000 : ℝ)^3603 := by
    have hnat : (4245759803 : ℕ)^4627*25000000000000^3603 ≤ 8320655303303^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4245759803 10000000000 8320655303303 25000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (561520381/1250000000 : ℝ)^4627 ≤ (17891663793921/50000000000000 : ℝ)^3603 := by
    have hnat : (561520381 : ℕ)^4627*50000000000000^3603 ≤ 17891663793921^3603*1250000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      561520381 1250000000 17891663793921 50000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1002647071/2500000000 : ℝ)^4627 ≤ (15467025593833/50000000000000 : ℝ)^3603 := by
    have hnat : (1002647071 : ℕ)^4627*50000000000000^3603 ≤ 15467025593833^3603*2500000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1002647071 2500000000 15467025593833 50000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4627/1024 : ℝ)) 4627 3603 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4245759803/10000000000 : ℝ), (561520381/1250000000 : ℝ), (1002647071/2500000000 : ℝ)] ![(8320655303303/25000000000000 : ℝ), (17891663793921/50000000000000 : ℝ), (15467025593833/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4245759803/10000000000 : ℝ)|^4627 ≤ (8320655303303/25000000000000 : ℝ)^3603
        have hw : |(4245759803/10000000000 : ℝ)|=(4245759803/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(561520381/1250000000 : ℝ)|^4627 ≤ (17891663793921/50000000000000 : ℝ)^3603
        have hw : |(561520381/1250000000 : ℝ)|=(561520381/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1002647071/2500000000 : ℝ)|^4627 ≤ (15467025593833/50000000000000 : ℝ)^3603
        have hw : |(1002647071/2500000000 : ℝ)|=(1002647071/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1565_s4 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (83813091/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7761/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11071/100000 : ℝ)*pair X i i ≤ pair X i h) :
    (5551/50000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (484/3125 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (7761/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (11071/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (7761/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (11071/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (7761/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (11071/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (7761/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (11071/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (7761/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (11071/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (7761/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (11071/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (11071/100000 : ℝ) ^ (4625/1024 : ℝ) ≤ (2409588273861809/50000000000000000000 : ℝ) := by
    have hpowers : (11071/100000 : ℝ)^4625 ≤ (2409588273861809/50000000000000000000 : ℝ)^1024 := by
      have hnat : (11071 : ℕ)^4625*50000000000000000000^1024 ≤ 2409588273861809^1024*100000^4625 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        11071 100000 2409588273861809 50000000000000000000 4625 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (11071/100000 : ℝ)) (X := (2409588273861809/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4625 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (7761/50000 : ℝ) ^ (4625/1024 : ℝ) ≤ (22173437357691289/100000000000000000000 : ℝ) := by
    have hpowers : (7761/50000 : ℝ)^4625 ≤ (22173437357691289/100000000000000000000 : ℝ)^1024 := by
      have hnat : (7761 : ℕ)^4625*100000000000000000000^1024 ≤ 22173437357691289^1024*50000^4625 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        7761 50000 22173437357691289 100000000000000000000 4625 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (7761/50000 : ℝ)) (X := (22173437357691289/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4625 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (25002409588273861809/25000000000000000000 : ℝ) ≤ (10000213390340811/10000000000000000 : ℝ) ^ (4625/1024 : ℝ) := by
    have hpowers : (25002409588273861809/25000000000000000000 : ℝ)^1024 ≤ (10000213390340811/10000000000000000 : ℝ)^4625 := by
      have hnat : (25002409588273861809 : ℕ)^1024*10000000000000000^4625 ≤ 10000213390340811^4625*25000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25002409588273861809 25000000000000000000 10000213390340811 10000000000000000 1024 4625 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000213390340811/10000000000000000 : ℝ)) (X := (25002409588273861809/25000000000000000000 : ℝ)) (by norm_num) 4625 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (100026992613905414907/100000000000000000000 : ℝ) ≤ (5000298784136269/5000000000000000 : ℝ) ^ (4625/1024 : ℝ) := by
    have hpowers : (100026992613905414907/100000000000000000000 : ℝ)^1024 ≤ (5000298784136269/5000000000000000 : ℝ)^4625 := by
      have hnat : (100026992613905414907 : ℕ)^1024*5000000000000000^4625 ≤ 5000298784136269^4625*100000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100026992613905414907 100000000000000000000 5000298784136269 5000000000000000 1024 4625 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000298784136269/5000000000000000 : ℝ)) (X := (100026992613905414907/100000000000000000000 : ℝ)) (by norm_num) 4625 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (50022173437357691289/50000000000000000000 : ℝ) ≤ (2000196349240853/2000000000000000 : ℝ) ^ (4625/1024 : ℝ) := by
    have hpowers : (50022173437357691289/50000000000000000000 : ℝ)^1024 ≤ (2000196349240853/2000000000000000 : ℝ)^4625 := by
      have hnat : (50022173437357691289 : ℕ)^1024*2000000000000000^4625 ≤ 2000196349240853^4625*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50022173437357691289 50000000000000000000 2000196349240853 2000000000000000 1024 4625 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2000196349240853/2000000000000000 : ℝ)) (X := (50022173437357691289/50000000000000000000 : ℝ)) (by norm_num) 4625 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(2409588273861809/50000000000000000000 : ℝ) ≤ ((44502443332642650527/44510000000000000000 : ℝ)+2*(384177931727/445100000000000 : ℝ)*(11071/100000 : ℝ))^(4625/1024 : ℝ) := by
    rw [show (44502443332642650527/44510000000000000000 : ℝ)+2*(384177931727/445100000000000 : ℝ)*(11071/100000 : ℝ)=(10000213390340811/10000000000000000 : ℝ) by norm_num, show 1+2*(2409588273861809/50000000000000000000 : ℝ)=(25002409588273861809/25000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(22173437357691289/100000000000000000000 : ℝ)+(2409588273861809/50000000000000000000 : ℝ) ≤ ((44502443332642650527/44510000000000000000 : ℝ)+(384177931727/445100000000000 : ℝ)*((7761/50000 : ℝ)+(11071/100000 : ℝ)))^(4625/1024 : ℝ) := by
    rw [show (44502443332642650527/44510000000000000000 : ℝ)+(384177931727/445100000000000 : ℝ)*((7761/50000 : ℝ)+(11071/100000 : ℝ))=(5000298784136269/5000000000000000 : ℝ) by norm_num, show 1+(22173437357691289/100000000000000000000 : ℝ)+(2409588273861809/50000000000000000000 : ℝ)=(100026992613905414907/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(22173437357691289/100000000000000000000 : ℝ) ≤ ((44502443332642650527/44510000000000000000 : ℝ)+2*(384177931727/445100000000000 : ℝ)*(7761/50000 : ℝ))^(4625/1024 : ℝ) := by
    rw [show (44502443332642650527/44510000000000000000 : ℝ)+2*(384177931727/445100000000000 : ℝ)*(7761/50000 : ℝ)=(2000196349240853/2000000000000000 : ℝ) by norm_num, show 1+2*(22173437357691289/100000000000000000000 : ℝ)=(50022173437357691289/50000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (44502443332642650527/44510000000000000000 : ℝ)*(X 1 0+X 2 0)+(384177931727/445100000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4625/1024 : ℝ)) (lo := (11071/100000 : ℝ)) (hi := (7761/50000 : ℝ)) (c := (44502443332642650527/44510000000000000000 : ℝ)) (alpha := (384177931727/445100000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (44502443332642650527/44510000000000000000 : ℝ)*(X 0 1+X 2 1)+(384177931727/445100000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4625/1024 : ℝ)) (lo := (11071/100000 : ℝ)) (hi := (7761/50000 : ℝ)) (c := (44502443332642650527/44510000000000000000 : ℝ)) (alpha := (384177931727/445100000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (44502443332642650527/44510000000000000000 : ℝ)*(X 0 2+X 1 2)+(384177931727/445100000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4625/1024 : ℝ)) (lo := (11071/100000 : ℝ)) (hi := (7761/50000 : ℝ)) (c := (44502443332642650527/44510000000000000000 : ℝ)) (alpha := (384177931727/445100000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-448110241/2500000000 : ℝ)*X 0 0+(5426601003/10000000000 : ℝ)*X 0 1+(1304932867/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1565_s4_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5348543733/10000000000 : ℝ)*X 1 0+(-949142909/5000000000 : ℝ)*X 1 1+(5219731457/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1565_s4_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5348543713/10000000000 : ℝ)*X 2 0+(1304932887/2500000000 : ℝ)*X 2 1+(-474571431/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1565_s4_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((132678009/312500000 : ℝ)*X 0 0+(4008033647/10000000000 : ℝ)*X 0 1+(561837343/1250000000 : ℝ)*X 0 2+(132678009/312500000 : ℝ)*X 1 0+(4008033647/10000000000 : ℝ)*X 1 1+(561837343/1250000000 : ℝ)*X 1 2+(132678009/312500000 : ℝ)*X 2 0+(4008033647/10000000000 : ℝ)*X 2 1+(561837343/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1565_s4_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-17924681/100000000 : ℝ)*X 0 0+(5220809669/10000000000 : ℝ)*X 0 1+(2712757389/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1565_s4_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((5293845117/10000000000 : ℝ)*X 1 0+(-1692502833/10000000000 : ℝ)*X 1 1+(108510293/200000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1565_s4_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5293844699/10000000000 : ℝ)*X 2 0+(2712757469/5000000000 : ℝ)*X 2 1+(-1692503011/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1565_s4_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4245759803/10000000000 : ℝ)*X 0 0+(561520381/1250000000 : ℝ)*X 0 1+(1002647071/2500000000 : ℝ)*X 0 2+(4245759803/10000000000 : ℝ)*X 1 0+(561520381/1250000000 : ℝ)*X 1 1+(1002647071/2500000000 : ℝ)*X 1 2+(4245759803/10000000000 : ℝ)*X 2 0+(561520381/1250000000 : ℝ)*X 2 1+(1002647071/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1565_s4_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (135301979174024491644248733/44510000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (318047071/50000000000000 : ℝ)*(base19) + (291592049/50000000000000 : ℝ)*(base23) + (18631193/100000000000000 : ℝ)*(lower2) + (7430151/25000000000000 : ℝ)*(upper3) + (19238747/20000000000000 : ℝ)*(upper5) + (68887980431931/2000000000000 : ℝ)*(major0) + (68887980431931/2000000000000 : ℝ)*(major1) + (68887980431931/2000000000000 : ℝ)*(major2) + (4833975183742419/100000000000000 : ℝ)*(sp0) + (2416993810605253/50000000000000 : ℝ)*(sp1) + (96679753482411/2000000000000 : ℝ)*(sp2) + (2054805714802561/100000000000000 : ℝ)*(sp3) + (13073562229/100000000000000 : ℝ)*(sp4) + (1984879429/50000000000000 : ℝ)*(sp7) + (2054809684561419/100000000000000 : ℝ)*(f.failure) + (604248532163081/12500000000000 : ℝ)*(f.sum) + (3638803604493/556375000000000000000000000 : ℝ)*base65 + (642327281324702363/89020000000000000000000000000000 : ℝ)*base68 + (1276646119247722363/89020000000000000000000000000000 : ℝ)*base70 + (534190221280322363/89020000000000000000000000000000 : ℝ)*base72 + (15788970771777/4451000000000000000000000000 : ℝ)*base73 + (1061593916699482363/89020000000000000000000000000000 : ℝ)*base76 + (602427901573362363/89020000000000000000000000000000 : ℝ)*base78 + (136219466621542363/89020000000000000000000000000000 : ℝ)*base80 + (1843284982157/2225500000000000000000000000 : ℝ)*base81 + (5736129/5000000000000000000000 : ℝ)*base89 + (5736129/5000000000000000000000 : ℝ)*base91 + (5736129/5000000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (99646086892476744129627/22255000000000000000000000000 : ℝ) := by norm_num
    linear_combination (21402321/10000000000000 : ℝ)*(base19) + (65377243/100000000000000 : ℝ)*(upper2) + (73031463/50000000000000 : ℝ)*(upper3) + (12759249/50000000000000 : ℝ)*(lower4) + (7108551/20000000000000 : ℝ)*(upper5) + (3480803316303613/100000000000000 : ℝ)*(major0) + (3480803316303613/100000000000000 : ℝ)*(major1) + (3480803316303613/100000000000000 : ℝ)*(major2) + (2689414813/50000000000000 : ℝ)*(sp0) + (1672112561/50000000000000 : ℝ)*(sp3) + (4885073873058517/100000000000000 : ℝ)*(sp4) + (4885079037864933/100000000000000 : ℝ)*(sp5) + (4885079251888143/100000000000000 : ℝ)*(sp6) + (2076523887244967/100000000000000 : ℝ)*(sp7) + (2076527231470089/100000000000000 : ℝ)*(f.failure) + (4885079251888143/100000000000000 : ℝ)*(f.sum) + (40039940587991/5563750000000000000000000000 : ℝ)*base66 + (18265354549000554051/4451000000000000000000000000000000 : ℝ)*base67 + (3789040149461554051/4451000000000000000000000000000000 : ℝ)*base69 + (13023464918346445949/4451000000000000000000000000000000 : ℝ)*base72 + (31249485956649/5563750000000000000000000000 : ℝ)*base73 + (9007244527005554051/4451000000000000000000000000000000 : ℝ)*base75 + (48159310832342445949/4451000000000000000000000000000000 : ℝ)*base78 + (12791339419732445949/4451000000000000000000000000000000 : ℝ)*base80 + (65771451021893/11127500000000000000000000000 : ℝ)*base81 + (16864901/5000000000000000000000 : ℝ)*base90 + (16864901/5000000000000000000000 : ℝ)*base92 + (16864901/5000000000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1565_s4 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (83813091/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7761/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11071/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (5551/50000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (484/3125 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1565_s4 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1565_s5_0 (p : ℝ) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-358493309/2000000000 : ℝ)*x 0 + (2713216987/5000000000 : ℝ)*x 1 + (10195081/19531250 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (358493309/2000000000 : ℝ)^4627 ≤ (10997049304221/100000000000000 : ℝ)^3603 := by
    have hnat : (358493309 : ℕ)^4627*100000000000000^3603 ≤ 10997049304221^3603*2000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      358493309 2000000000 10997049304221 100000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2713216987/5000000000 : ℝ)^4627 ≤ (11402538316447/25000000000000 : ℝ)^3603 := by
    have hnat : (2713216987 : ℕ)^4627*25000000000000^3603 ≤ 11402538316447^3603*5000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2713216987 5000000000 11402538316447 25000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (10195081/19531250 : ℝ)^4627 ≤ (8678559482531/20000000000000 : ℝ)^3603 := by
    have hnat : (10195081 : ℕ)^4627*20000000000000^3603 ≤ 8678559482531^3603*19531250^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      10195081 19531250 8678559482531 20000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4627/1024 : ℝ)) 4627 3603 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-358493309/2000000000 : ℝ), (2713216987/5000000000 : ℝ), (10195081/19531250 : ℝ)] ![(10997049304221/100000000000000 : ℝ), (11402538316447/25000000000000 : ℝ), (8678559482531/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-358493309/2000000000 : ℝ)|^4627 ≤ (10997049304221/100000000000000 : ℝ)^3603
        have hw : |(-358493309/2000000000 : ℝ)|=(358493309/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2713216987/5000000000 : ℝ)|^4627 ≤ (11402538316447/25000000000000 : ℝ)^3603
        have hw : |(2713216987/5000000000 : ℝ)|=(2713216987/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(10195081/19531250 : ℝ)|^4627 ≤ (8678559482531/20000000000000 : ℝ)^3603
        have hw : |(10195081/19531250 : ℝ)|=(10195081/19531250 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1565_s5_1 (p : ℝ) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5348499243/10000000000 : ℝ)*x 0 + (-949072777/5000000000 : ℝ)*x 1 + (208795259/400000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5348499243/10000000000 : ℝ)^4627 ≤ (22385324443361/50000000000000 : ℝ)^3603 := by
    have hnat : (5348499243 : ℕ)^4627*50000000000000^3603 ≤ 22385324443361^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5348499243 10000000000 22385324443361 50000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (949072777/5000000000 : ℝ)^4627 ≤ (11836553658061/100000000000000 : ℝ)^3603 := by
    have hnat : (949072777 : ℕ)^4627*100000000000000^3603 ≤ 11836553658061^3603*5000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      949072777 5000000000 11836553658061 100000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (208795259/400000000 : ℝ)^4627 ≤ (21696398722341/50000000000000 : ℝ)^3603 := by
    have hnat : (208795259 : ℕ)^4627*50000000000000^3603 ≤ 21696398722341^3603*400000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      208795259 400000000 21696398722341 50000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4627/1024 : ℝ)) 4627 3603 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5348499243/10000000000 : ℝ), (-949072777/5000000000 : ℝ), (208795259/400000000 : ℝ)] ![(22385324443361/50000000000000 : ℝ), (11836553658061/100000000000000 : ℝ), (21696398722341/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5348499243/10000000000 : ℝ)|^4627 ≤ (22385324443361/50000000000000 : ℝ)^3603
        have hw : |(5348499243/10000000000 : ℝ)|=(5348499243/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-949072777/5000000000 : ℝ)|^4627 ≤ (11836553658061/100000000000000 : ℝ)^3603
        have hw : |(-949072777/5000000000 : ℝ)|=(949072777/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(208795259/400000000 : ℝ)|^4627 ≤ (21696398722341/50000000000000 : ℝ)^3603
        have hw : |(208795259/400000000 : ℝ)|=(208795259/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1565_s5_2 (p : ℝ) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1069699847/2000000000 : ℝ)*x 0 + (130497037/250000000 : ℝ)*x 1 + (-1898145557/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1069699847/2000000000 : ℝ)^4627 ≤ (11192662200181/25000000000000 : ℝ)^3603 := by
    have hnat : (1069699847 : ℕ)^4627*25000000000000^3603 ≤ 11192662200181^3603*2000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1069699847 2000000000 11192662200181 25000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (130497037/250000000 : ℝ)^4627 ≤ (2169639874903/5000000000000 : ℝ)^3603 := by
    have hnat : (130497037 : ℕ)^4627*5000000000000^3603 ≤ 2169639874903^3603*250000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      130497037 250000000 2169639874903 5000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1898145557/10000000000 : ℝ)^4627 ≤ (2367310736417/20000000000000 : ℝ)^3603 := by
    have hnat : (1898145557 : ℕ)^4627*20000000000000^3603 ≤ 2367310736417^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1898145557 10000000000 2367310736417 20000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4627/1024 : ℝ)) 4627 3603 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1069699847/2000000000 : ℝ), (130497037/250000000 : ℝ), (-1898145557/10000000000 : ℝ)] ![(11192662200181/25000000000000 : ℝ), (2169639874903/5000000000000 : ℝ), (2367310736417/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1069699847/2000000000 : ℝ)|^4627 ≤ (11192662200181/25000000000000 : ℝ)^3603
        have hw : |(1069699847/2000000000 : ℝ)|=(1069699847/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(130497037/250000000 : ℝ)|^4627 ≤ (2169639874903/5000000000000 : ℝ)^3603
        have hw : |(130497037/250000000 : ℝ)|=(130497037/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1898145557/10000000000 : ℝ)|^4627 ≤ (2367310736417/20000000000000 : ℝ)^3603
        have hw : |(-1898145557/10000000000 : ℝ)|=(1898145557/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1565_s5_3 (p : ℝ) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (42457119/100000000 : ℝ)*x 0 + (2004202319/5000000000 : ℝ)*x 1 + (4494324271/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (42457119/100000000 : ℝ)^4627 ≤ (6656427795503/20000000000000 : ℝ)^3603 := by
    have hnat : (42457119 : ℕ)^4627*20000000000000^3603 ≤ 6656427795503^3603*100000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      42457119 100000000 6656427795503 20000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2004202319/5000000000 : ℝ)^4627 ≤ (1932026460987/6250000000000 : ℝ)^3603 := by
    have hnat : (2004202319 : ℕ)^4627*6250000000000^3603 ≤ 1932026460987^3603*5000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2004202319 5000000000 1932026460987 6250000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4494324271/10000000000 : ℝ)^4627 ≤ (35805437637529/100000000000000 : ℝ)^3603 := by
    have hnat : (4494324271 : ℕ)^4627*100000000000000^3603 ≤ 35805437637529^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4494324271 10000000000 35805437637529 100000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4627/1024 : ℝ)) 4627 3603 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(42457119/100000000 : ℝ), (2004202319/5000000000 : ℝ), (4494324271/10000000000 : ℝ)] ![(6656427795503/20000000000000 : ℝ), (1932026460987/6250000000000 : ℝ), (35805437637529/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(42457119/100000000 : ℝ)|^4627 ≤ (6656427795503/20000000000000 : ℝ)^3603
        have hw : |(42457119/100000000 : ℝ)|=(42457119/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2004202319/5000000000 : ℝ)|^4627 ≤ (1932026460987/6250000000000 : ℝ)^3603
        have hw : |(2004202319/5000000000 : ℝ)|=(2004202319/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4494324271/10000000000 : ℝ)|^4627 ≤ (35805437637529/100000000000000 : ℝ)^3603
        have hw : |(4494324271/10000000000 : ℝ)|=(4494324271/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1565_s5_4 (p : ℝ) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-358498699/2000000000 : ℝ)*x 0 + (2610478163/5000000000 : ℝ)*x 1 + (678168897/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (358498699/2000000000 : ℝ)^4627 ≤ (10997261638469/100000000000000 : ℝ)^3603 := by
    have hnat : (358498699 : ℕ)^4627*100000000000000^3603 ≤ 10997261638469^3603*2000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      358498699 2000000000 10997261638469 100000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2610478163/5000000000 : ℝ)^4627 ≤ (5425534057311/12500000000000 : ℝ)^3603 := by
    have hnat : (2610478163 : ℕ)^4627*12500000000000^3603 ≤ 5425534057311^3603*5000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2610478163 5000000000 5425534057311 12500000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (678168897/1250000000 : ℝ)^4627 ≤ (45598465880121/100000000000000 : ℝ)^3603 := by
    have hnat : (678168897 : ℕ)^4627*100000000000000^3603 ≤ 45598465880121^3603*1250000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      678168897 1250000000 45598465880121 100000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4627/1024 : ℝ)) 4627 3603 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-358498699/2000000000 : ℝ), (2610478163/5000000000 : ℝ), (678168897/1250000000 : ℝ)] ![(10997261638469/100000000000000 : ℝ), (5425534057311/12500000000000 : ℝ), (45598465880121/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-358498699/2000000000 : ℝ)|^4627 ≤ (10997261638469/100000000000000 : ℝ)^3603
        have hw : |(-358498699/2000000000 : ℝ)|=(358498699/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2610478163/5000000000 : ℝ)|^4627 ≤ (5425534057311/12500000000000 : ℝ)^3603
        have hw : |(2610478163/5000000000 : ℝ)|=(2610478163/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(678168897/1250000000 : ℝ)|^4627 ≤ (45598465880121/100000000000000 : ℝ)^3603
        have hw : |(678168897/1250000000 : ℝ)|=(678168897/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1565_s5_5 (p : ℝ) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5293884603/10000000000 : ℝ)*x 0 + (-423168967/2500000000 : ℝ)*x 1 + (5425351171/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5293884603/10000000000 : ℝ)^4627 ≤ (44184411411573/100000000000000 : ℝ)^3603 := by
    have hnat : (5293884603 : ℕ)^4627*100000000000000^3603 ≤ 44184411411573^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5293884603 10000000000 44184411411573 100000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (423168967/2500000000 : ℝ)^4627 ≤ (10217122743733/100000000000000 : ℝ)^3603 := by
    have hnat : (423168967 : ℕ)^4627*100000000000000^3603 ≤ 10217122743733^3603*2500000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      423168967 2500000000 10217122743733 100000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5425351171/10000000000 : ℝ)^4627 ≤ (22799232913077/50000000000000 : ℝ)^3603 := by
    have hnat : (5425351171 : ℕ)^4627*50000000000000^3603 ≤ 22799232913077^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5425351171 10000000000 22799232913077 50000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4627/1024 : ℝ)) 4627 3603 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5293884603/10000000000 : ℝ), (-423168967/2500000000 : ℝ), (5425351171/10000000000 : ℝ)] ![(44184411411573/100000000000000 : ℝ), (10217122743733/100000000000000 : ℝ), (22799232913077/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5293884603/10000000000 : ℝ)|^4627 ≤ (44184411411573/100000000000000 : ℝ)^3603
        have hw : |(5293884603/10000000000 : ℝ)|=(5293884603/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-423168967/2500000000 : ℝ)|^4627 ≤ (10217122743733/100000000000000 : ℝ)^3603
        have hw : |(-423168967/2500000000 : ℝ)|=(423168967/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5425351171/10000000000 : ℝ)|^4627 ≤ (22799232913077/50000000000000 : ℝ)^3603
        have hw : |(5425351171/10000000000 : ℝ)|=(5425351171/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1565_s5_6 (p : ℝ) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5293884603/10000000000 : ℝ)*x 0 + (5425351171/10000000000 : ℝ)*x 1 + (-1692675869/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5293884603/10000000000 : ℝ)^4627 ≤ (44184411411573/100000000000000 : ℝ)^3603 := by
    have hnat : (5293884603 : ℕ)^4627*100000000000000^3603 ≤ 44184411411573^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5293884603 10000000000 44184411411573 100000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5425351171/10000000000 : ℝ)^4627 ≤ (22799232913077/50000000000000 : ℝ)^3603 := by
    have hnat : (5425351171 : ℕ)^4627*50000000000000^3603 ≤ 22799232913077^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5425351171 10000000000 22799232913077 50000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1692675869/10000000000 : ℝ)^4627 ≤ (2043424550297/20000000000000 : ℝ)^3603 := by
    have hnat : (1692675869 : ℕ)^4627*20000000000000^3603 ≤ 2043424550297^3603*10000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1692675869 10000000000 2043424550297 20000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4627/1024 : ℝ)) 4627 3603 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5293884603/10000000000 : ℝ), (5425351171/10000000000 : ℝ), (-1692675869/10000000000 : ℝ)] ![(44184411411573/100000000000000 : ℝ), (22799232913077/50000000000000 : ℝ), (2043424550297/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5293884603/10000000000 : ℝ)|^4627 ≤ (44184411411573/100000000000000 : ℝ)^3603
        have hw : |(5293884603/10000000000 : ℝ)|=(5293884603/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5425351171/10000000000 : ℝ)|^4627 ≤ (22799232913077/50000000000000 : ℝ)^3603
        have hw : |(5425351171/10000000000 : ℝ)|=(5425351171/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1692675869/10000000000 : ℝ)|^4627 ≤ (2043424550297/20000000000000 : ℝ)^3603
        have hw : |(-1692675869/10000000000 : ℝ)|=(1692675869/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1565_s5_7 (p : ℝ) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2122887659/5000000000 : ℝ)*x 0 + (2245897813/5000000000 : ℝ)*x 1 + (2005475981/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2122887659/5000000000 : ℝ)^4627 ≤ (4160347175227/12500000000000 : ℝ)^3603 := by
    have hnat : (2122887659 : ℕ)^4627*12500000000000^3603 ≤ 4160347175227^3603*5000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2122887659 5000000000 4160347175227 12500000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2245897813/5000000000 : ℝ)^4627 ≤ (35779569035873/100000000000000 : ℝ)^3603 := by
    have hnat : (2245897813 : ℕ)^4627*100000000000000^3603 ≤ 35779569035873^3603*5000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2245897813 5000000000 35779569035873 100000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2005475981/5000000000 : ℝ)^4627 ≤ (15468826771639/50000000000000 : ℝ)^3603 := by
    have hnat : (2005475981 : ℕ)^4627*50000000000000^3603 ≤ 15468826771639^3603*5000000000^4627 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2005475981 5000000000 15468826771639 50000000000000 4627 3603 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4627/1024 : ℝ)) 4627 3603 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2122887659/5000000000 : ℝ), (2245897813/5000000000 : ℝ), (2005475981/5000000000 : ℝ)] ![(4160347175227/12500000000000 : ℝ), (35779569035873/100000000000000 : ℝ), (15468826771639/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2122887659/5000000000 : ℝ)|^4627 ≤ (4160347175227/12500000000000 : ℝ)^3603
        have hw : |(2122887659/5000000000 : ℝ)|=(2122887659/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2245897813/5000000000 : ℝ)|^4627 ≤ (35779569035873/100000000000000 : ℝ)^3603
        have hw : |(2245897813/5000000000 : ℝ)|=(2245897813/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2005475981/5000000000 : ℝ)|^4627 ≤ (15468826771639/50000000000000 : ℝ)^3603
        have hw : |(2005475981/5000000000 : ℝ)|=(2005475981/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1565_s5 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (83813091/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (484/3125 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5551/50000 : ℝ)*pair X i i ≤ pair X i h) :
    (2221/20000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (3097/20000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (484/3125 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (5551/50000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (484/3125 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (5551/50000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (484/3125 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (5551/50000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (484/3125 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (5551/50000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (484/3125 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (5551/50000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (484/3125 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (5551/50000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (5551/50000 : ℝ) ^ (4625/1024 : ℝ) ≤ (1220106331722581/25000000000000000000 : ℝ) := by
    have hpowers : (5551/50000 : ℝ)^4625 ≤ (1220106331722581/25000000000000000000 : ℝ)^1024 := by
      have hnat : (5551 : ℕ)^4625*25000000000000000000^1024 ≤ 1220106331722581^1024*50000^4625 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5551 50000 1220106331722581 25000000000000000000 4625 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (5551/50000 : ℝ)) (X := (1220106331722581/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4625 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (484/3125 : ℝ) ^ (4625/1024 : ℝ) ≤ (4390982259989991/20000000000000000000 : ℝ) := by
    have hpowers : (484/3125 : ℝ)^4625 ≤ (4390982259989991/20000000000000000000 : ℝ)^1024 := by
      have hnat : (484 : ℕ)^4625*20000000000000000000^1024 ≤ 4390982259989991^1024*3125^4625 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        484 3125 4390982259989991 20000000000000000000 4625 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (484/3125 : ℝ)) (X := (4390982259989991/20000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4625 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (12501220106331722581/12500000000000000000 : ℝ) ≤ (10000216102298161/10000000000000000 : ℝ) ^ (4625/1024 : ℝ) := by
    have hpowers : (12501220106331722581/12500000000000000000 : ℝ)^1024 ≤ (10000216102298161/10000000000000000 : ℝ)^4625 := by
      have hnat : (12501220106331722581 : ℕ)^1024*10000000000000000^4625 ≤ 10000216102298161^4625*12500000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12501220106331722581 12500000000000000000 10000216102298161 10000000000000000 1024 4625 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000216102298161/10000000000000000 : ℝ)) (X := (12501220106331722581/12500000000000000000 : ℝ)) (by norm_num) 4625 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (100026835336626840279/100000000000000000000 : ℝ) ≤ (100005940867981/100000000000000 : ℝ) ^ (4625/1024 : ℝ) := by
    have hpowers : (100026835336626840279/100000000000000000000 : ℝ)^1024 ≤ (100005940867981/100000000000000 : ℝ)^4625 := by
      have hnat : (100026835336626840279 : ℕ)^1024*100000000000000^4625 ≤ 100005940867981^4625*100000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100026835336626840279 100000000000000000000 100005940867981 100000000000000 1024 4625 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (100005940867981/100000000000000 : ℝ)) (X := (100026835336626840279/100000000000000000000 : ℝ)) (by norm_num) 4625 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (10004390982259989991/10000000000000000000 : ℝ) ≤ (10000972071298039/10000000000000000 : ℝ) ^ (4625/1024 : ℝ) := by
    have hpowers : (10004390982259989991/10000000000000000000 : ℝ)^1024 ≤ (10000972071298039/10000000000000000 : ℝ)^4625 := by
      have hnat : (10004390982259989991 : ℕ)^1024*10000000000000000^4625 ≤ 10000972071298039^4625*10000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10004390982259989991 10000000000000000000 10000972071298039 10000000000000000 1024 4625 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000972071298039/10000000000000000 : ℝ)) (X := (10004390982259989991/10000000000000000000 : ℝ)) (by norm_num) 4625 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(1220106331722581/25000000000000000000 : ℝ) ≤ ((1461751835228102953/1462000000000000000 : ℝ)+2*(125994833313/146200000000000 : ℝ)*(5551/50000 : ℝ))^(4625/1024 : ℝ) := by
    rw [show (1461751835228102953/1462000000000000000 : ℝ)+2*(125994833313/146200000000000 : ℝ)*(5551/50000 : ℝ)=(10000216102298161/10000000000000000 : ℝ) by norm_num, show 1+2*(1220106331722581/25000000000000000000 : ℝ)=(12501220106331722581/12500000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(4390982259989991/20000000000000000000 : ℝ)+(1220106331722581/25000000000000000000 : ℝ) ≤ ((1461751835228102953/1462000000000000000 : ℝ)+(125994833313/146200000000000 : ℝ)*((484/3125 : ℝ)+(5551/50000 : ℝ)))^(4625/1024 : ℝ) := by
    rw [show (1461751835228102953/1462000000000000000 : ℝ)+(125994833313/146200000000000 : ℝ)*((484/3125 : ℝ)+(5551/50000 : ℝ))=(100005940867981/100000000000000 : ℝ) by norm_num, show 1+(4390982259989991/20000000000000000000 : ℝ)+(1220106331722581/25000000000000000000 : ℝ)=(100026835336626840279/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(4390982259989991/20000000000000000000 : ℝ) ≤ ((1461751835228102953/1462000000000000000 : ℝ)+2*(125994833313/146200000000000 : ℝ)*(484/3125 : ℝ))^(4625/1024 : ℝ) := by
    rw [show (1461751835228102953/1462000000000000000 : ℝ)+2*(125994833313/146200000000000 : ℝ)*(484/3125 : ℝ)=(10000972071298039/10000000000000000 : ℝ) by norm_num, show 1+2*(4390982259989991/20000000000000000000 : ℝ)=(10004390982259989991/10000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (1461751835228102953/1462000000000000000 : ℝ)*(X 1 0+X 2 0)+(125994833313/146200000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4625/1024 : ℝ)) (lo := (5551/50000 : ℝ)) (hi := (484/3125 : ℝ)) (c := (1461751835228102953/1462000000000000000 : ℝ)) (alpha := (125994833313/146200000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (1461751835228102953/1462000000000000000 : ℝ)*(X 0 1+X 2 1)+(125994833313/146200000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4625/1024 : ℝ)) (lo := (5551/50000 : ℝ)) (hi := (484/3125 : ℝ)) (c := (1461751835228102953/1462000000000000000 : ℝ)) (alpha := (125994833313/146200000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (1461751835228102953/1462000000000000000 : ℝ)*(X 0 2+X 1 2)+(125994833313/146200000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4625/1024 : ℝ)) (lo := (5551/50000 : ℝ)) (hi := (484/3125 : ℝ)) (c := (1461751835228102953/1462000000000000000 : ℝ)) (alpha := (125994833313/146200000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-358493309/2000000000 : ℝ)*X 0 0+(2713216987/5000000000 : ℝ)*X 0 1+(10195081/19531250 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1565_s5_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5348499243/10000000000 : ℝ)*X 1 0+(-949072777/5000000000 : ℝ)*X 1 1+(208795259/400000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1565_s5_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((1069699847/2000000000 : ℝ)*X 2 0+(130497037/250000000 : ℝ)*X 2 1+(-1898145557/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1565_s5_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((42457119/100000000 : ℝ)*X 0 0+(2004202319/5000000000 : ℝ)*X 0 1+(4494324271/10000000000 : ℝ)*X 0 2+(42457119/100000000 : ℝ)*X 1 0+(2004202319/5000000000 : ℝ)*X 1 1+(4494324271/10000000000 : ℝ)*X 1 2+(42457119/100000000 : ℝ)*X 2 0+(2004202319/5000000000 : ℝ)*X 2 1+(4494324271/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1565_s5_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-358498699/2000000000 : ℝ)*X 0 0+(2610478163/5000000000 : ℝ)*X 0 1+(678168897/1250000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1565_s5_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((5293884603/10000000000 : ℝ)*X 1 0+(-423168967/2500000000 : ℝ)*X 1 1+(5425351171/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1565_s5_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5293884603/10000000000 : ℝ)*X 2 0+(5425351171/10000000000 : ℝ)*X 2 1+(-1692675869/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1565_s5_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((2122887659/5000000000 : ℝ)*X 0 0+(2245897813/5000000000 : ℝ)*X 0 1+(2005475981/5000000000 : ℝ)*X 0 2+(2122887659/5000000000 : ℝ)*X 1 0+(2245897813/5000000000 : ℝ)*X 1 1+(2005475981/5000000000 : ℝ)*X 1 2+(2122887659/5000000000 : ℝ)*X 2 0+(2245897813/5000000000 : ℝ)*X 2 1+(2005475981/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1565_s5_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (402721314912964194652941297/73100000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (947009527/100000000000000 : ℝ)*(base19) + (87623111/10000000000000 : ℝ)*(base23) + (33982699/100000000000000 : ℝ)*(lower2) + (8764257/6250000000000 : ℝ)*(upper3) + (89907857/100000000000000 : ℝ)*(upper5) + (3449691210685917/100000000000000 : ℝ)*(major0) + (3449691210685917/100000000000000 : ℝ)*(major1) + (3449691210685917/100000000000000 : ℝ)*(major2) + (4841400138160679/100000000000000 : ℝ)*(sp0) + (968282893727797/20000000000000 : ℝ)*(sp1) + (4841414539417403/100000000000000 : ℝ)*(sp2) + (1028979874890033/50000000000000 : ℝ)*(sp3) + (7638743917/50000000000000 : ℝ)*(sp4) + (35361519/500000000000 : ℝ)*(sp7) + (1028983411041933/50000000000000 : ℝ)*(f.failure) + (4841415415648513/100000000000000 : ℝ)*(f.sum) + (19141551474371/7310000000000000000000000000 : ℝ)*base65 + (390962312977822901/146200000000000000000000000000000 : ℝ)*base67 + (656417854733822901/146200000000000000000000000000000 : ℝ)*base69 + (1171551742292422901/146200000000000000000000000000000 : ℝ)*base71 + (3785198339441/7310000000000000000000000000 : ℝ)*base73 + (469914812575222901/146200000000000000000000000000000 : ℝ)*base75 + (111850096477577099/146200000000000000000000000000000 : ℝ)*base78 + (662050527724177099/146200000000000000000000000000000 : ℝ)*base80 + (30655246653371/7310000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base86 + (10344903/2500000000000000000000 : ℝ)*base89 + (10344903/2500000000000000000000 : ℝ)*base91 + (10344903/2500000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (61804644971655767894667/7310000000000000000000000000 : ℝ) := by norm_num
    linear_combination (663161039/50000000000000 : ℝ)*(base19) + (1445690177/100000000000000 : ℝ)*(base23) + (54061353/12500000000000 : ℝ)*(lower1) + (42952181/25000000000000 : ℝ)*(upper3) + (27613833/50000000000000 : ℝ)*(lower4) + (90793721/50000000000000 : ℝ)*(upper5) + (3486069090904391/100000000000000 : ℝ)*(major0) + (3486069090904391/100000000000000 : ℝ)*(major1) + (3486069090904391/100000000000000 : ℝ)*(major2) + (1458294001/100000000000000 : ℝ)*(sp2) + (2446234644481173/50000000000000 : ℝ)*(sp4) + (4892467962640269/100000000000000 : ℝ)*(sp5) + (611558298122271/12500000000000 : ℝ)*(sp6) + (519917152754871/25000000000000 : ℝ)*(sp7) + (519917152754871/25000000000000 : ℝ)*(f.failure) + (2446234644481173/50000000000000 : ℝ)*(f.sum) + (39685632275637/7310000000000000000000000000 : ℝ)*base66 + (5880046161634403377/146200000000000000000000000000000 : ℝ)*base68 + (362336629083203377/146200000000000000000000000000000 : ℝ)*base70 + (14045417966396203377/146200000000000000000000000000000 : ℝ)*base72 + (19592575699137/7310000000000000000000000000 : ℝ)*base74 + (11336574782658196623/146200000000000000000000000000000 : ℝ)*base75 + (58048905465396623/146200000000000000000000000000000 : ℝ)*base77 + (485686721131196623/146200000000000000000000000000000 : ℝ)*base79 + (31113483413907/7310000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base85 + (16316261/1250000000000000000000 : ℝ)*base89 + (16316261/1250000000000000000000 : ℝ)*base91 + (16316261/1250000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1565_s5 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (83813091/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (484/3125 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5551/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2221/20000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (3097/20000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1565_s5 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1565_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (83813091/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (633/4000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10791/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2221/20000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (3097/20000 : ℝ)*pair X i i := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1565_s3 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_w1565_s4 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_w1565_s5 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  exact h2
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (83813091/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (633/4000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10791/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2221/20000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (3097/20000 : ℝ)*pair X i i := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1565_b1 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution

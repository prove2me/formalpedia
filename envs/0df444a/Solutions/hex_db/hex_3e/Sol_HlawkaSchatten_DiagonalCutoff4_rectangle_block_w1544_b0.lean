-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1544_b0
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T00:08:41.16262+00:00
-- url     : https://prove2.me/submissions/5d7f9f9a-8ca4-4b07-94ce-7da1bf8c6fe2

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
theorem support_rectangle_w1544_s0_0 (p : ℝ) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-206551797/1250000000 : ℝ)*x 0 + (5888611993/10000000000 : ℝ)*x 1 + (19018627/39062500 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (206551797/1250000000 : ℝ)^4585 ≤ (615405716669/6250000000000 : ℝ)^3561 := by
    have hnat : (206551797 : ℕ)^4585*6250000000000^3561 ≤ 615405716669^3561*1250000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      206551797 1250000000 615405716669 6250000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5888611993/10000000000 : ℝ)^4585 ≤ (6321031401793/12500000000000 : ℝ)^3561 := by
    have hnat : (5888611993 : ℕ)^4585*12500000000000^3561 ≤ 6321031401793^3561*10000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5888611993 10000000000 6321031401793 12500000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (19018627/39062500 : ℝ)^4585 ≤ (19792628646269/50000000000000 : ℝ)^3561 := by
    have hnat : (19018627 : ℕ)^4585*50000000000000^3561 ≤ 19792628646269^3561*39062500^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      19018627 39062500 19792628646269 50000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4585/1024 : ℝ)) 4585 3561 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-206551797/1250000000 : ℝ), (5888611993/10000000000 : ℝ), (19018627/39062500 : ℝ)] ![(615405716669/6250000000000 : ℝ), (6321031401793/12500000000000 : ℝ), (19792628646269/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-206551797/1250000000 : ℝ)|^4585 ≤ (615405716669/6250000000000 : ℝ)^3561
        have hw : |(-206551797/1250000000 : ℝ)|=(206551797/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5888611993/10000000000 : ℝ)|^4585 ≤ (6321031401793/12500000000000 : ℝ)^3561
        have hw : |(5888611993/10000000000 : ℝ)|=(5888611993/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(19018627/39062500 : ℝ)|^4585 ≤ (19792628646269/50000000000000 : ℝ)^3561
        have hw : |(19018627/39062500 : ℝ)|=(19018627/39062500 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1544_s0_1 (p : ℝ) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (109421033/200000000 : ℝ)*x 0 + (-1110873129/5000000000 : ℝ)*x 1 + (608596073/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (109421033/200000000 : ℝ)^4585 ≤ (45999228063239/100000000000000 : ℝ)^3561 := by
    have hnat : (109421033 : ℕ)^4585*100000000000000^3561 ≤ 45999228063239^3561*200000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      109421033 200000000 45999228063239 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1110873129/5000000000 : ℝ)^4585 ≤ (14415513871757/100000000000000 : ℝ)^3561 := by
    have hnat : (1110873129 : ℕ)^4585*100000000000000^3561 ≤ 14415513871757^3561*5000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1110873129 5000000000 14415513871757 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (608596073/1250000000 : ℝ)^4585 ≤ (19792629023133/50000000000000 : ℝ)^3561 := by
    have hnat : (608596073 : ℕ)^4585*50000000000000^3561 ≤ 19792629023133^3561*1250000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      608596073 1250000000 19792629023133 50000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4585/1024 : ℝ)) 4585 3561 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(109421033/200000000 : ℝ), (-1110873129/5000000000 : ℝ), (608596073/1250000000 : ℝ)] ![(45999228063239/100000000000000 : ℝ), (14415513871757/100000000000000 : ℝ), (19792629023133/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(109421033/200000000 : ℝ)|^4585 ≤ (45999228063239/100000000000000 : ℝ)^3561
        have hw : |(109421033/200000000 : ℝ)|=(109421033/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1110873129/5000000000 : ℝ)|^4585 ≤ (14415513871757/100000000000000 : ℝ)^3561
        have hw : |(-1110873129/5000000000 : ℝ)|=(1110873129/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(608596073/1250000000 : ℝ)|^4585 ≤ (19792629023133/50000000000000 : ℝ)^3561
        have hw : |(608596073/1250000000 : ℝ)|=(608596073/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1544_s0_2 (p : ℝ) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2735525787/5000000000 : ℝ)*x 0 + (4868768547/10000000000 : ℝ)*x 1 + (-2221746403/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2735525787/5000000000 : ℝ)^4585 ≤ (45999227240503/100000000000000 : ℝ)^3561 := by
    have hnat : (2735525787 : ℕ)^4585*100000000000000^3561 ≤ 45999227240503^3561*5000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2735525787 5000000000 45999227240503 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4868768547/10000000000 : ℝ)^4585 ≤ (19792628829467/50000000000000 : ℝ)^3561 := by
    have hnat : (4868768547 : ℕ)^4585*50000000000000^3561 ≤ 19792628829467^3561*10000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4868768547 10000000000 19792628829467 50000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2221746403/10000000000 : ℝ)^4585 ≤ (14415515083111/100000000000000 : ℝ)^3561 := by
    have hnat : (2221746403 : ℕ)^4585*100000000000000^3561 ≤ 14415515083111^3561*10000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2221746403 10000000000 14415515083111 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4585/1024 : ℝ)) 4585 3561 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2735525787/5000000000 : ℝ), (4868768547/10000000000 : ℝ), (-2221746403/10000000000 : ℝ)] ![(45999227240503/100000000000000 : ℝ), (19792628829467/50000000000000 : ℝ), (14415515083111/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2735525787/5000000000 : ℝ)|^4585 ≤ (45999227240503/100000000000000 : ℝ)^3561
        have hw : |(2735525787/5000000000 : ℝ)|=(2735525787/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4868768547/10000000000 : ℝ)|^4585 ≤ (19792628829467/50000000000000 : ℝ)^3561
        have hw : |(4868768547/10000000000 : ℝ)|=(4868768547/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2221746403/10000000000 : ℝ)|^4585 ≤ (14415515083111/100000000000000 : ℝ)^3561
        have hw : |(-2221746403/10000000000 : ℝ)|=(2221746403/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1544_s0_3 (p : ℝ) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2068311599/5000000000 : ℝ)*x 0 + (772993207/2500000000 : ℝ)*x 1 + (2728397611/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2068311599/5000000000 : ℝ)^4585 ≤ (32092888050021/100000000000000 : ℝ)^3561 := by
    have hnat : (2068311599 : ℕ)^4585*100000000000000^3561 ≤ 32092888050021^3561*5000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2068311599 5000000000 32092888050021 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (772993207/2500000000 : ℝ)^4585 ≤ (551553966729/2500000000000 : ℝ)^3561 := by
    have hnat : (772993207 : ℕ)^4585*2500000000000^3561 ≤ 551553966729^3561*2500000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      772993207 2500000000 551553966729 2500000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2728397611/5000000000 : ℝ)^4585 ≤ (1833798130759/4000000000000 : ℝ)^3561 := by
    have hnat : (2728397611 : ℕ)^4585*4000000000000^3561 ≤ 1833798130759^3561*5000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2728397611 5000000000 1833798130759 4000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4585/1024 : ℝ)) 4585 3561 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2068311599/5000000000 : ℝ), (772993207/2500000000 : ℝ), (2728397611/5000000000 : ℝ)] ![(32092888050021/100000000000000 : ℝ), (551553966729/2500000000000 : ℝ), (1833798130759/4000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2068311599/5000000000 : ℝ)|^4585 ≤ (32092888050021/100000000000000 : ℝ)^3561
        have hw : |(2068311599/5000000000 : ℝ)|=(2068311599/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(772993207/2500000000 : ℝ)|^4585 ≤ (551553966729/2500000000000 : ℝ)^3561
        have hw : |(772993207/2500000000 : ℝ)|=(772993207/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2728397611/5000000000 : ℝ)|^4585 ≤ (1833798130759/4000000000000 : ℝ)^3561
        have hw : |(2728397611/5000000000 : ℝ)|=(2728397611/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1544_s0_4 (p : ℝ) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-827835877/5000000000 : ℝ)*x 0 + (2447307771/5000000000 : ℝ)*x 1 + (293092171/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (827835877/5000000000 : ℝ)^4585 ≤ (3948596151/40000000000 : ℝ)^3561 := by
    have hnat : (827835877 : ℕ)^4585*40000000000^3561 ≤ 3948596151^3561*5000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      827835877 5000000000 3948596151 40000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2447307771/5000000000 : ℝ)^4585 ≤ (39856041485313/100000000000000 : ℝ)^3561 := by
    have hnat : (2447307771 : ℕ)^4585*100000000000000^3561 ≤ 39856041485313^3561*5000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2447307771 5000000000 39856041485313 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (293092171/500000000 : ℝ)^4585 ≤ (50272468133377/100000000000000 : ℝ)^3561 := by
    have hnat : (293092171 : ℕ)^4585*100000000000000^3561 ≤ 50272468133377^3561*500000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      293092171 500000000 50272468133377 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4585/1024 : ℝ)) 4585 3561 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-827835877/5000000000 : ℝ), (2447307771/5000000000 : ℝ), (293092171/500000000 : ℝ)] ![(3948596151/40000000000 : ℝ), (39856041485313/100000000000000 : ℝ), (50272468133377/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-827835877/5000000000 : ℝ)|^4585 ≤ (3948596151/40000000000 : ℝ)^3561
        have hw : |(-827835877/5000000000 : ℝ)|=(827835877/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2447307771/5000000000 : ℝ)|^4585 ≤ (39856041485313/100000000000000 : ℝ)^3561
        have hw : |(2447307771/5000000000 : ℝ)|=(2447307771/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(293092171/500000000 : ℝ)|^4585 ≤ (50272468133377/100000000000000 : ℝ)^3561
        have hw : |(293092171/500000000 : ℝ)|=(293092171/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1544_s0_5 (p : ℝ) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5192305909/10000000000 : ℝ)*x 0 + (-153583959/1250000000 : ℝ)*x 1 + (2930921631/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5192305909/10000000000 : ℝ)^4585 ≤ (10751012638299/25000000000000 : ℝ)^3561 := by
    have hnat : (5192305909 : ℕ)^4585*25000000000000^3561 ≤ 10751012638299^3561*10000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5192305909 10000000000 10751012638299 25000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (153583959/1250000000 : ℝ)^4585 ≤ (6723483039959/100000000000000 : ℝ)^3561 := by
    have hnat : (153583959 : ℕ)^4585*100000000000000^3561 ≤ 6723483039959^3561*1250000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      153583959 1250000000 6723483039959 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2930921631/5000000000 : ℝ)^4585 ≤ (25136233194339/50000000000000 : ℝ)^3561 := by
    have hnat : (2930921631 : ℕ)^4585*50000000000000^3561 ≤ 25136233194339^3561*5000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2930921631 5000000000 25136233194339 50000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4585/1024 : ℝ)) 4585 3561 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5192305909/10000000000 : ℝ), (-153583959/1250000000 : ℝ), (2930921631/5000000000 : ℝ)] ![(10751012638299/25000000000000 : ℝ), (6723483039959/100000000000000 : ℝ), (25136233194339/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5192305909/10000000000 : ℝ)|^4585 ≤ (10751012638299/25000000000000 : ℝ)^3561
        have hw : |(5192305909/10000000000 : ℝ)|=(5192305909/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-153583959/1250000000 : ℝ)|^4585 ≤ (6723483039959/100000000000000 : ℝ)^3561
        have hw : |(-153583959/1250000000 : ℝ)|=(153583959/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2930921631/5000000000 : ℝ)|^4585 ≤ (25136233194339/50000000000000 : ℝ)^3561
        have hw : |(2930921631/5000000000 : ℝ)|=(2930921631/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1544_s0_6 (p : ℝ) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2596152467/5000000000 : ℝ)*x 0 + (586184469/1000000000 : ℝ)*x 1 + (-1228670909/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2596152467/5000000000 : ℝ)^4585 ≤ (8600808031177/20000000000000 : ℝ)^3561 := by
    have hnat : (2596152467 : ℕ)^4585*20000000000000^3561 ≤ 8600808031177^3561*5000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2596152467 5000000000 8600808031177 20000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (586184469/1000000000 : ℝ)^4585 ≤ (25136241078611/50000000000000 : ℝ)^3561 := by
    have hnat : (586184469 : ℕ)^4585*50000000000000^3561 ≤ 25136241078611^3561*1000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      586184469 1000000000 25136241078611 50000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1228670909/10000000000 : ℝ)^4585 ≤ (6723477664069/100000000000000 : ℝ)^3561 := by
    have hnat : (1228670909 : ℕ)^4585*100000000000000^3561 ≤ 6723477664069^3561*10000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1228670909 10000000000 6723477664069 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4585/1024 : ℝ)) 4585 3561 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2596152467/5000000000 : ℝ), (586184469/1000000000 : ℝ), (-1228670909/10000000000 : ℝ)] ![(8600808031177/20000000000000 : ℝ), (25136241078611/50000000000000 : ℝ), (6723477664069/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2596152467/5000000000 : ℝ)|^4585 ≤ (8600808031177/20000000000000 : ℝ)^3561
        have hw : |(2596152467/5000000000 : ℝ)|=(2596152467/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(586184469/1000000000 : ℝ)|^4585 ≤ (25136241078611/50000000000000 : ℝ)^3561
        have hw : |(586184469/1000000000 : ℝ)|=(586184469/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1228670909/10000000000 : ℝ)|^4585 ≤ (6723477664069/100000000000000 : ℝ)^3561
        have hw : |(-1228670909/10000000000 : ℝ)|=(1228670909/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1544_s0_7 (p : ℝ) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2072086831/5000000000 : ℝ)*x 0 + (1349214893/2500000000 : ℝ)*x 1 + (3154042071/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2072086831/5000000000 : ℝ)^4585 ≤ (321683308427/1000000000000 : ℝ)^3561 := by
    have hnat : (2072086831 : ℕ)^4585*1000000000000^3561 ≤ 321683308427^3561*5000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2072086831 5000000000 321683308427 1000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1349214893/2500000000 : ℝ)^4585 ≤ (45197634394239/100000000000000 : ℝ)^3561 := by
    have hnat : (1349214893 : ℕ)^4585*100000000000000^3561 ≤ 45197634394239^3561*2500000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1349214893 2500000000 45197634394239 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3154042071/10000000000 : ℝ)^4585 ≤ (2829254343873/12500000000000 : ℝ)^3561 := by
    have hnat : (3154042071 : ℕ)^4585*12500000000000^3561 ≤ 2829254343873^3561*10000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3154042071 10000000000 2829254343873 12500000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4585/1024 : ℝ)) 4585 3561 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2072086831/5000000000 : ℝ), (1349214893/2500000000 : ℝ), (3154042071/10000000000 : ℝ)] ![(321683308427/1000000000000 : ℝ), (45197634394239/100000000000000 : ℝ), (2829254343873/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2072086831/5000000000 : ℝ)|^4585 ≤ (321683308427/1000000000000 : ℝ)^3561
        have hw : |(2072086831/5000000000 : ℝ)|=(2072086831/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1349214893/2500000000 : ℝ)|^4585 ≤ (45197634394239/100000000000000 : ℝ)^3561
        have hw : |(1349214893/2500000000 : ℝ)|=(1349214893/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3154042071/10000000000 : ℝ)|^4585 ≤ (2829254343873/12500000000000 : ℝ)^3561
        have hw : |(3154042071/10000000000 : ℝ)|=(3154042071/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1544_s0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (82970237/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    (323/10000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (6269/25000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (2/5 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (0 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (2/5 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (0 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (2/5 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (0 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (2/5 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (0 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (2/5 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (0 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (2/5 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (0 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have base1 : ((1 : ℝ)*N 0+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have base19 : ((1 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 2).2]
  have base23 : ((1 : ℝ)*X 2 1+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 1).2]
  have base39 : ((-1 : ℝ)*N 0+(-1 : ℝ)*N 1+(1 : ℝ)*P 2) ≤ (0 : ℝ) := by
    linarith only [f.Ptriangle 2, f.sum]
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
  have hpowlo : (0 : ℝ) ^ (4583/1024 : ℝ) ≤ (0 : ℝ) := by
    have hpowers : (0 : ℝ)^4583 ≤ (0 : ℝ)^1024 := by
      have hnat : (0 : ℕ)^4583*1^1024 ≤ 0^1024*1^4583 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        0 1 0 1 4583 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (0 : ℝ)) (X := (0 : ℝ)) (by norm_num) (by norm_num) 4583 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (2/5 : ℝ) ^ (4583/1024 : ℝ) ≤ (82785694703103/5000000000000000 : ℝ) := by
    have hpowers : (2/5 : ℝ)^4583 ≤ (82785694703103/5000000000000000 : ℝ)^1024 := by
      have hnat : (2 : ℕ)^4583*5000000000000000^1024 ≤ 82785694703103^1024*5^4583 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 5 82785694703103 5000000000000000 4583 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2/5 : ℝ)) (X := (82785694703103/5000000000000000 : ℝ)) (by norm_num) (by norm_num) 4583 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (1 : ℝ) ≤ (1 : ℝ) ^ (4583/1024 : ℝ) := by
    have hpowers : (1 : ℝ)^1024 ≤ (1 : ℝ)^4583 := by
      have hnat : (1 : ℕ)^1024*1^4583 ≤ 1^4583*1^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 1024 4583 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) 4583 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (5082785694703103/5000000000000000 : ℝ) ≤ (1254594852942031/1250000000000000 : ℝ) ^ (4583/1024 : ℝ) := by
    have hpowers : (5082785694703103/5000000000000000 : ℝ)^1024 ≤ (1254594852942031/1250000000000000 : ℝ)^4583 := by
      have hnat : (5082785694703103 : ℕ)^1024*1250000000000000^4583 ≤ 1254594852942031^4583*5000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5082785694703103 5000000000000000 1254594852942031 1250000000000000 1024 4583 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1254594852942031/1250000000000000 : ℝ)) (X := (5082785694703103/5000000000000000 : ℝ)) (by norm_num) 4583 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (2582785694703103/2500000000000000 : ℝ) ≤ (629594852942031/625000000000000 : ℝ) ^ (4583/1024 : ℝ) := by
    have hpowers : (2582785694703103/2500000000000000 : ℝ)^1024 ≤ (629594852942031/625000000000000 : ℝ)^4583 := by
      have hnat : (2582785694703103 : ℕ)^1024*625000000000000^4583 ≤ 629594852942031^4583*2500000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2582785694703103 2500000000000000 629594852942031 625000000000000 1024 4583 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (629594852942031/625000000000000 : ℝ)) (X := (2582785694703103/2500000000000000 : ℝ)) (by norm_num) 4583 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(0 : ℝ) ≤ ((1 : ℝ)+2*(4594852942031/500000000000000 : ℝ)*(0 : ℝ))^(4583/1024 : ℝ) := by
    rw [show (1 : ℝ)+2*(4594852942031/500000000000000 : ℝ)*(0 : ℝ)=(1 : ℝ) by norm_num, show 1+2*(0 : ℝ)=(1 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(82785694703103/5000000000000000 : ℝ)+(0 : ℝ) ≤ ((1 : ℝ)+(4594852942031/500000000000000 : ℝ)*((2/5 : ℝ)+(0 : ℝ)))^(4583/1024 : ℝ) := by
    rw [show (1 : ℝ)+(4594852942031/500000000000000 : ℝ)*((2/5 : ℝ)+(0 : ℝ))=(1254594852942031/1250000000000000 : ℝ) by norm_num, show 1+(82785694703103/5000000000000000 : ℝ)+(0 : ℝ)=(5082785694703103/5000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(82785694703103/5000000000000000 : ℝ) ≤ ((1 : ℝ)+2*(4594852942031/500000000000000 : ℝ)*(2/5 : ℝ))^(4583/1024 : ℝ) := by
    rw [show (1 : ℝ)+2*(4594852942031/500000000000000 : ℝ)*(2/5 : ℝ)=(629594852942031/625000000000000 : ℝ) by norm_num, show 1+2*(82785694703103/5000000000000000 : ℝ)=(2582785694703103/2500000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (1 : ℝ)*(X 1 0+X 2 0)+(4594852942031/500000000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4583/1024 : ℝ)) (lo := (0 : ℝ)) (hi := (2/5 : ℝ)) (c := (1 : ℝ)) (alpha := (4594852942031/500000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (1 : ℝ)*(X 0 1+X 2 1)+(4594852942031/500000000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4583/1024 : ℝ)) (lo := (0 : ℝ)) (hi := (2/5 : ℝ)) (c := (1 : ℝ)) (alpha := (4594852942031/500000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (1 : ℝ)*(X 0 2+X 1 2)+(4594852942031/500000000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4583/1024 : ℝ)) (lo := (0 : ℝ)) (hi := (2/5 : ℝ)) (c := (1 : ℝ)) (alpha := (4594852942031/500000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-206551797/1250000000 : ℝ)*X 0 0+(5888611993/10000000000 : ℝ)*X 0 1+(19018627/39062500 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1544_s0_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((109421033/200000000 : ℝ)*X 1 0+(-1110873129/5000000000 : ℝ)*X 1 1+(608596073/1250000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1544_s0_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((2735525787/5000000000 : ℝ)*X 2 0+(4868768547/10000000000 : ℝ)*X 2 1+(-2221746403/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1544_s0_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((2068311599/5000000000 : ℝ)*X 0 0+(772993207/2500000000 : ℝ)*X 0 1+(2728397611/5000000000 : ℝ)*X 0 2+(2068311599/5000000000 : ℝ)*X 1 0+(772993207/2500000000 : ℝ)*X 1 1+(2728397611/5000000000 : ℝ)*X 1 2+(2068311599/5000000000 : ℝ)*X 2 0+(772993207/2500000000 : ℝ)*X 2 1+(2728397611/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1544_s0_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-827835877/5000000000 : ℝ)*X 0 0+(2447307771/5000000000 : ℝ)*X 0 1+(293092171/500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1544_s0_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((5192305909/10000000000 : ℝ)*X 1 0+(-153583959/1250000000 : ℝ)*X 1 1+(2930921631/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1544_s0_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((2596152467/5000000000 : ℝ)*X 2 0+(586184469/1000000000 : ℝ)*X 2 1+(-1228670909/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1544_s0_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((2072086831/5000000000 : ℝ)*X 0 0+(1349214893/2500000000 : ℝ)*X 0 1+(3154042071/10000000000 : ℝ)*X 0 2+(2072086831/5000000000 : ℝ)*X 1 0+(1349214893/2500000000 : ℝ)*X 1 1+(3154042071/10000000000 : ℝ)*X 1 2+(2072086831/5000000000 : ℝ)*X 2 0+(1349214893/2500000000 : ℝ)*X 2 1+(3154042071/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1544_s0_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (19491069999296471896869/2500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (46211463/50000000000000 : ℝ)*(base1) + (50017237/3125000000000 : ℝ)*(base19) + (1586930443/100000000000000 : ℝ)*(base23) + (57015897/25000000000000 : ℝ)*(upper3) + (181627513/100000000000000 : ℝ)*(upper5) + (70171181652711/10000000000000 : ℝ)*(major0) + (70171181652711/10000000000000 : ℝ)*(major1) + (70171181652711/10000000000000 : ℝ)*(major2) + (980548275370247/100000000000000 : ℝ)*(sp0) + (980552173896127/100000000000000 : ℝ)*(sp1) + (245138046879317/25000000000000 : ℝ)*(sp2) + (422866995220521/100000000000000 : ℝ)*(sp3) + (559150039/10000000000000 : ℝ)*(sp4) + (627770531/25000000000000 : ℝ)*(sp7) + (422869598725571/100000000000000 : ℝ)*(f.failure) + (980553774447711/100000000000000 : ℝ)*(f.sum) + (5696766288959/2500000000000000000000000000 : ℝ)*base66 + (16966617161041/5000000000000000000000000000 : ℝ)*base67 + (46359671653959/5000000000000000000000000000 : ℝ)*base70 + (30362861983959/5000000000000000000000000000 : ℝ)*base72 + (5005878121041/2500000000000000000000000000 : ℝ)*base73 + (22523061173959/5000000000000000000000000000 : ℝ)*base76 + (28820963393959/5000000000000000000000000000 : ℝ)*base78 + (10359062563959/5000000000000000000000000000 : ℝ)*base80 + (16587249158959/2500000000000000000000000000 : ℝ)*base82 + (23830327/5000000000000000000000 : ℝ)*base89 + (23830327/5000000000000000000000 : ℝ)*base91 + (23830327/5000000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (14856297398590576939389/12500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (86942803/25000000000000 : ℝ)*(base19) + (350728709/50000000000000 : ℝ)*(base23) + (581534067/100000000000000 : ℝ)*(base39) + (4484521/100000000000000 : ℝ)*(upper2) + (359480109/100000000000000 : ℝ)*(upper5) + (739873179036507/100000000000000 : ℝ)*(major0) + (739873179036507/100000000000000 : ℝ)*(major1) + (18496814937561/2500000000000 : ℝ)*(major2) + (642337839/50000000000000 : ℝ)*(sp1) + (687614241/100000000000000 : ℝ)*(sp2) + (206775823818233/20000000000000 : ℝ)*(sp4) + (41355099465771/4000000000000 : ℝ)*(sp5) + (1033878311553573/100000000000000 : ℝ)*(sp6) + (222933308915493/50000000000000 : ℝ)*(sp7) + (222933308915493/50000000000000 : ℝ)*(f.failure) + (64617481289077/6250000000000 : ℝ)*(f.sum) + (41957738681357/50000000000000000000000000000 : ℝ)*base65 + (363186998891/1250000000000000000000000000 : ℝ)*base67 + (4356911574283/50000000000000000000000000000 : ℝ)*base70 + (3952807982359/1250000000000000000000000000 : ℝ)*base72 + (262384241381357/50000000000000000000000000000 : ℝ)*base73 + (88666053325717/50000000000000000000000000000 : ℝ)*base75 + (44493641325717/50000000000000000000000000000 : ℝ)*base77 + (40164755724283/50000000000000000000000000000 : ℝ)*base80 + (16033428075717/25000000000000000000000000000 : ℝ)*base81 + (7818159/2500000000000000000000 : ℝ)*base90 + (7818159/2500000000000000000000 : ℝ)*base92 + (7818159/2500000000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1544_s0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (82970237/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (323/10000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (6269/25000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1544_s0 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1544_s1_0 (p : ℝ) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-359536291/2000000000 : ℝ)*x 0 + (5550127989/10000000000 : ℝ)*x 1 + (204549827/400000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (359536291/2000000000 : ℝ)^4585 ≤ (2194967891607/20000000000000 : ℝ)^3561 := by
    have hnat : (359536291 : ℕ)^4585*20000000000000^3561 ≤ 2194967891607^3561*2000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      359536291 2000000000 2194967891607 20000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5550127989/10000000000 : ℝ)^4585 ≤ (23428520076999/50000000000000 : ℝ)^3561 := by
    have hnat : (5550127989 : ℕ)^4585*50000000000000^3561 ≤ 23428520076999^3561*10000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5550127989 10000000000 23428520076999 50000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (204549827/400000000 : ℝ)^4585 ≤ (21084060185227/50000000000000 : ℝ)^3561 := by
    have hnat : (204549827 : ℕ)^4585*50000000000000^3561 ≤ 21084060185227^3561*400000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      204549827 400000000 21084060185227 50000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4585/1024 : ℝ)) 4585 3561 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-359536291/2000000000 : ℝ), (5550127989/10000000000 : ℝ), (204549827/400000000 : ℝ)] ![(2194967891607/20000000000000 : ℝ), (23428520076999/50000000000000 : ℝ), (21084060185227/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-359536291/2000000000 : ℝ)|^4585 ≤ (2194967891607/20000000000000 : ℝ)^3561
        have hw : |(-359536291/2000000000 : ℝ)|=(359536291/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5550127989/10000000000 : ℝ)|^4585 ≤ (23428520076999/50000000000000 : ℝ)^3561
        have hw : |(5550127989/10000000000 : ℝ)|=(5550127989/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(204549827/400000000 : ℝ)|^4585 ≤ (21084060185227/50000000000000 : ℝ)^3561
        have hw : |(204549827/400000000 : ℝ)|=(204549827/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1544_s1_1 (p : ℝ) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5380907533/10000000000 : ℝ)*x 0 + (-506647629/2500000000 : ℝ)*x 1 + (5113745307/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5380907533/10000000000 : ℝ)^4585 ≤ (22512847890681/50000000000000 : ℝ)^3561 := by
    have hnat : (5380907533 : ℕ)^4585*50000000000000^3561 ≤ 22512847890681^3561*10000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5380907533 10000000000 22512847890681 50000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (506647629/2500000000 : ℝ)^4585 ≤ (1280618774191/10000000000000 : ℝ)^3561 := by
    have hnat : (506647629 : ℕ)^4585*10000000000000^3561 ≤ 1280618774191^3561*2500000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      506647629 2500000000 1280618774191 10000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5113745307/10000000000 : ℝ)^4585 ≤ (21084058231651/50000000000000 : ℝ)^3561 := by
    have hnat : (5113745307 : ℕ)^4585*50000000000000^3561 ≤ 21084058231651^3561*10000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5113745307 10000000000 21084058231651 50000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4585/1024 : ℝ)) 4585 3561 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5380907533/10000000000 : ℝ), (-506647629/2500000000 : ℝ), (5113745307/10000000000 : ℝ)] ![(22512847890681/50000000000000 : ℝ), (1280618774191/10000000000000 : ℝ), (21084058231651/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5380907533/10000000000 : ℝ)|^4585 ≤ (22512847890681/50000000000000 : ℝ)^3561
        have hw : |(5380907533/10000000000 : ℝ)|=(5380907533/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-506647629/2500000000 : ℝ)|^4585 ≤ (1280618774191/10000000000000 : ℝ)^3561
        have hw : |(-506647629/2500000000 : ℝ)|=(506647629/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5113745307/10000000000 : ℝ)|^4585 ≤ (21084058231651/50000000000000 : ℝ)^3561
        have hw : |(5113745307/10000000000 : ℝ)|=(5113745307/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1544_s1_2 (p : ℝ) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (538090739/1000000000 : ℝ)*x 0 + (2556872737/5000000000 : ℝ)*x 1 + (-2026590487/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (538090739/1000000000 : ℝ)^4585 ≤ (45025694240697/100000000000000 : ℝ)^3561 := by
    have hnat : (538090739 : ℕ)^4585*100000000000000^3561 ≤ 45025694240697^3561*1000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      538090739 1000000000 45025694240697 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2556872737/5000000000 : ℝ)^4585 ≤ (8433623647277/20000000000000 : ℝ)^3561 := by
    have hnat : (2556872737 : ℕ)^4585*20000000000000^3561 ≤ 8433623647277^3561*5000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2556872737 5000000000 8433623647277 20000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2026590487/10000000000 : ℝ)^4585 ≤ (12806187505961/100000000000000 : ℝ)^3561 := by
    have hnat : (2026590487 : ℕ)^4585*100000000000000^3561 ≤ 12806187505961^3561*10000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2026590487 10000000000 12806187505961 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4585/1024 : ℝ)) 4585 3561 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(538090739/1000000000 : ℝ), (2556872737/5000000000 : ℝ), (-2026590487/10000000000 : ℝ)] ![(45025694240697/100000000000000 : ℝ), (8433623647277/20000000000000 : ℝ), (12806187505961/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(538090739/1000000000 : ℝ)|^4585 ≤ (45025694240697/100000000000000 : ℝ)^3561
        have hw : |(538090739/1000000000 : ℝ)|=(538090739/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2556872737/5000000000 : ℝ)|^4585 ≤ (8433623647277/20000000000000 : ℝ)^3561
        have hw : |(2556872737/5000000000 : ℝ)|=(2556872737/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2026590487/10000000000 : ℝ)|^4585 ≤ (12806187505961/100000000000000 : ℝ)^3561
        have hw : |(-2026590487/10000000000 : ℝ)|=(2026590487/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1544_s1_3 (p : ℝ) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (847587123/2000000000 : ℝ)*x 0 + (1878421531/5000000000 : ℝ)*x 1 + (1192182797/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (847587123/2000000000 : ℝ)^4585 ≤ (82771150277/250000000000 : ℝ)^3561 := by
    have hnat : (847587123 : ℕ)^4585*250000000000^3561 ≤ 82771150277^3561*2000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      847587123 2000000000 82771150277 250000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1878421531/5000000000 : ℝ)^4585 ≤ (28350407713931/100000000000000 : ℝ)^3561 := by
    have hnat : (1878421531 : ℕ)^4585*100000000000000^3561 ≤ 28350407713931^3561*5000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1878421531 5000000000 28350407713931 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1192182797/2500000000 : ℝ)^4585 ≤ (19270566081229/50000000000000 : ℝ)^3561 := by
    have hnat : (1192182797 : ℕ)^4585*50000000000000^3561 ≤ 19270566081229^3561*2500000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1192182797 2500000000 19270566081229 50000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4585/1024 : ℝ)) 4585 3561 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(847587123/2000000000 : ℝ), (1878421531/5000000000 : ℝ), (1192182797/2500000000 : ℝ)] ![(82771150277/250000000000 : ℝ), (28350407713931/100000000000000 : ℝ), (19270566081229/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(847587123/2000000000 : ℝ)|^4585 ≤ (82771150277/250000000000 : ℝ)^3561
        have hw : |(847587123/2000000000 : ℝ)|=(847587123/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1878421531/5000000000 : ℝ)|^4585 ≤ (28350407713931/100000000000000 : ℝ)^3561
        have hw : |(1878421531/5000000000 : ℝ)|=(1878421531/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1192182797/2500000000 : ℝ)|^4585 ≤ (19270566081229/50000000000000 : ℝ)^3561
        have hw : |(1192182797/2500000000 : ℝ)|=(1192182797/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1544_s1_4 (p : ℝ) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-1797929321/10000000000 : ℝ)*x 0 + (2559205599/5000000000 : ℝ)*x 1 + (70981/128000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1797929321/10000000000 : ℝ)^4585 ≤ (10976787859161/100000000000000 : ℝ)^3561 := by
    have hnat : (1797929321 : ℕ)^4585*100000000000000^3561 ≤ 10976787859161^3561*10000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1797929321 10000000000 10976787859161 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2559205599/5000000000 : ℝ)^4585 ≤ (21108830970619/50000000000000 : ℝ)^3561 := by
    have hnat : (2559205599 : ℕ)^4585*50000000000000^3561 ≤ 21108830970619^3561*5000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2559205599 5000000000 21108830970619 50000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (70981/128000 : ℝ)^4585 ≤ (2340277509059/5000000000000 : ℝ)^3561 := by
    have hnat : (70981 : ℕ)^4585*5000000000000^3561 ≤ 2340277509059^3561*128000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      70981 128000 2340277509059 5000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4585/1024 : ℝ)) 4585 3561 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1797929321/10000000000 : ℝ), (2559205599/5000000000 : ℝ), (70981/128000 : ℝ)] ![(10976787859161/100000000000000 : ℝ), (21108830970619/50000000000000 : ℝ), (2340277509059/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1797929321/10000000000 : ℝ)|^4585 ≤ (10976787859161/100000000000000 : ℝ)^3561
        have hw : |(-1797929321/10000000000 : ℝ)|=(1797929321/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2559205599/5000000000 : ℝ)|^4585 ≤ (21108830970619/50000000000000 : ℝ)^3561
        have hw : |(2559205599/5000000000 : ℝ)|=(2559205599/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(70981/128000 : ℝ)|^4585 ≤ (2340277509059/5000000000000 : ℝ)^3561
        have hw : |(70981/128000 : ℝ)|=(70981/128000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1544_s1_5 (p : ℝ) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2632772877/5000000000 : ℝ)*x 0 + (-797473213/5000000000 : ℝ)*x 1 + (693173811/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2632772877/5000000000 : ℝ)^4585 ≤ (8757330469937/20000000000000 : ℝ)^3561 := by
    have hnat : (2632772877 : ℕ)^4585*20000000000000^3561 ≤ 8757330469937^3561*5000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2632772877 5000000000 8757330469937 20000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (797473213/5000000000 : ℝ)^4585 ≤ (9407798954221/100000000000000 : ℝ)^3561 := by
    have hnat : (797473213 : ℕ)^4585*100000000000000^3561 ≤ 9407798954221^3561*5000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      797473213 5000000000 9407798954221 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (693173811/1250000000 : ℝ)^4585 ≤ (46805548692323/100000000000000 : ℝ)^3561 := by
    have hnat : (693173811 : ℕ)^4585*100000000000000^3561 ≤ 46805548692323^3561*1250000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      693173811 1250000000 46805548692323 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4585/1024 : ℝ)) 4585 3561 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2632772877/5000000000 : ℝ), (-797473213/5000000000 : ℝ), (693173811/1250000000 : ℝ)] ![(8757330469937/20000000000000 : ℝ), (9407798954221/100000000000000 : ℝ), (46805548692323/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2632772877/5000000000 : ℝ)|^4585 ≤ (8757330469937/20000000000000 : ℝ)^3561
        have hw : |(2632772877/5000000000 : ℝ)|=(2632772877/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-797473213/5000000000 : ℝ)|^4585 ≤ (9407798954221/100000000000000 : ℝ)^3561
        have hw : |(-797473213/5000000000 : ℝ)|=(797473213/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(693173811/1250000000 : ℝ)|^4585 ≤ (46805548692323/100000000000000 : ℝ)^3561
        have hw : |(693173811/1250000000 : ℝ)|=(693173811/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1544_s1_6 (p : ℝ) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1053109337/2000000000 : ℝ)*x 0 + (1386347577/2500000000 : ℝ)*x 1 + (-159494537/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1053109337/2000000000 : ℝ)^4585 ≤ (21893331158927/50000000000000 : ℝ)^3561 := by
    have hnat : (1053109337 : ℕ)^4585*50000000000000^3561 ≤ 21893331158927^3561*2000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1053109337 2000000000 21893331158927 50000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1386347577/2500000000 : ℝ)^4585 ≤ (46805546736159/100000000000000 : ℝ)^3561 := by
    have hnat : (1386347577 : ℕ)^4585*100000000000000^3561 ≤ 46805546736159^3561*2500000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1386347577 2500000000 46805546736159 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (159494537/1000000000 : ℝ)^4585 ≤ (9407790934243/100000000000000 : ℝ)^3561 := by
    have hnat : (159494537 : ℕ)^4585*100000000000000^3561 ≤ 9407790934243^3561*1000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      159494537 1000000000 9407790934243 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4585/1024 : ℝ)) 4585 3561 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1053109337/2000000000 : ℝ), (1386347577/2500000000 : ℝ), (-159494537/1000000000 : ℝ)] ![(21893331158927/50000000000000 : ℝ), (46805546736159/100000000000000 : ℝ), (9407790934243/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1053109337/2000000000 : ℝ)|^4585 ≤ (21893331158927/50000000000000 : ℝ)^3561
        have hw : |(1053109337/2000000000 : ℝ)|=(1053109337/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1386347577/2500000000 : ℝ)|^4585 ≤ (46805546736159/100000000000000 : ℝ)^3561
        have hw : |(1386347577/2500000000 : ℝ)|=(1386347577/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-159494537/1000000000 : ℝ)|^4585 ≤ (9407790934243/100000000000000 : ℝ)^3561
        have hw : |(-159494537/1000000000 : ℝ)|=(159494537/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1544_s1_7 (p : ℝ) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (21192547/50000000 : ℝ)*x 0 + (2378955677/5000000000 : ℝ)*x 1 + (376782857/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (21192547/50000000 : ℝ)^4585 ≤ (33114231889067/100000000000000 : ℝ)^3561 := by
    have hnat : (21192547 : ℕ)^4585*100000000000000^3561 ≤ 33114231889067^3561*50000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      21192547 50000000 33114231889067 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2378955677/5000000000 : ℝ)^4585 ≤ (4803572047437/12500000000000 : ℝ)^3561 := by
    have hnat : (2378955677 : ℕ)^4585*12500000000000^3561 ≤ 4803572047437^3561*5000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2378955677 5000000000 4803572047437 12500000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (376782857/1000000000 : ℝ)^4585 ≤ (28457191715849/100000000000000 : ℝ)^3561 := by
    have hnat : (376782857 : ℕ)^4585*100000000000000^3561 ≤ 28457191715849^3561*1000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      376782857 1000000000 28457191715849 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4585/1024 : ℝ)) 4585 3561 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(21192547/50000000 : ℝ), (2378955677/5000000000 : ℝ), (376782857/1000000000 : ℝ)] ![(33114231889067/100000000000000 : ℝ), (4803572047437/12500000000000 : ℝ), (28457191715849/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(21192547/50000000 : ℝ)|^4585 ≤ (33114231889067/100000000000000 : ℝ)^3561
        have hw : |(21192547/50000000 : ℝ)|=(21192547/50000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2378955677/5000000000 : ℝ)|^4585 ≤ (4803572047437/12500000000000 : ℝ)^3561
        have hw : |(2378955677/5000000000 : ℝ)|=(2378955677/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(376782857/1000000000 : ℝ)|^4585 ≤ (28457191715849/100000000000000 : ℝ)^3561
        have hw : |(376782857/1000000000 : ℝ)|=(376782857/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1544_s1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (82970237/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (6269/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (323/10000 : ℝ)*pair X i i ≤ pair X i h) :
    (1753/20000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (9001/50000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (6269/25000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (323/10000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (6269/25000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (323/10000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (6269/25000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (323/10000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (6269/25000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (323/10000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (6269/25000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (323/10000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (6269/25000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (323/10000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have base1 : ((1 : ℝ)*N 0+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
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
  have hpowlo : (323/10000 : ℝ) ^ (4583/1024 : ℝ) ≤ (21271973009807/100000000000000000000 : ℝ) := by
    have hpowers : (323/10000 : ℝ)^4583 ≤ (21271973009807/100000000000000000000 : ℝ)^1024 := by
      have hnat : (323 : ℕ)^4583*100000000000000000000^1024 ≤ 21271973009807^1024*10000^4583 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        323 10000 21271973009807 100000000000000000000 4583 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (323/10000 : ℝ)) (X := (21271973009807/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4583 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (6269/25000 : ℝ) ^ (4583/1024 : ℝ) ≤ (102399709821480381/50000000000000000000 : ℝ) := by
    have hpowers : (6269/25000 : ℝ)^4583 ≤ (102399709821480381/50000000000000000000 : ℝ)^1024 := by
      have hnat : (6269 : ℕ)^4583*50000000000000000000^1024 ≤ 102399709821480381^1024*25000^4583 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        6269 25000 102399709821480381 50000000000000000000 4583 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (6269/25000 : ℝ)) (X := (102399709821480381/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4583 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (50000021271973009807/50000000000000000000 : ℝ) ≤ (10000000950578083/10000000000000000 : ℝ) ^ (4583/1024 : ℝ) := by
    have hpowers : (50000021271973009807/50000000000000000000 : ℝ)^1024 ≤ (10000000950578083/10000000000000000 : ℝ)^4583 := by
      have hnat : (50000021271973009807 : ℕ)^1024*10000000000000000^4583 ≤ 10000000950578083^4583*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50000021271973009807 50000000000000000000 10000000950578083 10000000000000000 1024 4583 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000000950578083/10000000000000000 : ℝ)) (X := (50000021271973009807/50000000000000000000 : ℝ)) (by norm_num) 4583 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (100204820691615970569/100000000000000000000 : ℝ) ≤ (10004572764354303/10000000000000000 : ℝ) ^ (4583/1024 : ℝ) := by
    have hpowers : (100204820691615970569/100000000000000000000 : ℝ)^1024 ≤ (10004572764354303/10000000000000000 : ℝ)^4583 := by
      have hnat : (100204820691615970569 : ℕ)^1024*10000000000000000^4583 ≤ 10004572764354303^4583*100000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100204820691615970569 100000000000000000000 10004572764354303 10000000000000000 1024 4583 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10004572764354303/10000000000000000 : ℝ)) (X := (100204820691615970569/100000000000000000000 : ℝ)) (by norm_num) 4583 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (25102399709821480381/25000000000000000000 : ℝ) ≤ (10009144578130523/10000000000000000 : ℝ) ^ (4583/1024 : ℝ) := by
    have hpowers : (25102399709821480381/25000000000000000000 : ℝ)^1024 ≤ (10009144578130523/10000000000000000 : ℝ)^4583 := by
      have hnat : (25102399709821480381 : ℕ)^1024*10000000000000000^4583 ≤ 10009144578130523^4583*25000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25102399709821480381 25000000000000000000 10009144578130523 10000000000000000 1024 4583 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10009144578130523/10000000000000000 : ℝ)) (X := (25102399709821480381/25000000000000000000 : ℝ)) (by norm_num) 4583 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(21271973009807/100000000000000000000 : ℝ) ≤ ((109215243424667210009/109230000000000000000 : ℝ)+2*(228590688811/109230000000000 : ℝ)*(323/10000 : ℝ))^(4583/1024 : ℝ) := by
    rw [show (109215243424667210009/109230000000000000000 : ℝ)+2*(228590688811/109230000000000 : ℝ)*(323/10000 : ℝ)=(10000000950578083/10000000000000000 : ℝ) by norm_num, show 1+2*(21271973009807/100000000000000000000 : ℝ)=(50000021271973009807/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(102399709821480381/50000000000000000000 : ℝ)+(21271973009807/100000000000000000000 : ℝ) ≤ ((109215243424667210009/109230000000000000000 : ℝ)+(228590688811/109230000000000 : ℝ)*((6269/25000 : ℝ)+(323/10000 : ℝ)))^(4583/1024 : ℝ) := by
    rw [show (109215243424667210009/109230000000000000000 : ℝ)+(228590688811/109230000000000 : ℝ)*((6269/25000 : ℝ)+(323/10000 : ℝ))=(10004572764354303/10000000000000000 : ℝ) by norm_num, show 1+(102399709821480381/50000000000000000000 : ℝ)+(21271973009807/100000000000000000000 : ℝ)=(100204820691615970569/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(102399709821480381/50000000000000000000 : ℝ) ≤ ((109215243424667210009/109230000000000000000 : ℝ)+2*(228590688811/109230000000000 : ℝ)*(6269/25000 : ℝ))^(4583/1024 : ℝ) := by
    rw [show (109215243424667210009/109230000000000000000 : ℝ)+2*(228590688811/109230000000000 : ℝ)*(6269/25000 : ℝ)=(10009144578130523/10000000000000000 : ℝ) by norm_num, show 1+2*(102399709821480381/50000000000000000000 : ℝ)=(25102399709821480381/25000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (109215243424667210009/109230000000000000000 : ℝ)*(X 1 0+X 2 0)+(228590688811/109230000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4583/1024 : ℝ)) (lo := (323/10000 : ℝ)) (hi := (6269/25000 : ℝ)) (c := (109215243424667210009/109230000000000000000 : ℝ)) (alpha := (228590688811/109230000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (109215243424667210009/109230000000000000000 : ℝ)*(X 0 1+X 2 1)+(228590688811/109230000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4583/1024 : ℝ)) (lo := (323/10000 : ℝ)) (hi := (6269/25000 : ℝ)) (c := (109215243424667210009/109230000000000000000 : ℝ)) (alpha := (228590688811/109230000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (109215243424667210009/109230000000000000000 : ℝ)*(X 0 2+X 1 2)+(228590688811/109230000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4583/1024 : ℝ)) (lo := (323/10000 : ℝ)) (hi := (6269/25000 : ℝ)) (c := (109215243424667210009/109230000000000000000 : ℝ)) (alpha := (228590688811/109230000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-359536291/2000000000 : ℝ)*X 0 0+(5550127989/10000000000 : ℝ)*X 0 1+(204549827/400000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1544_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5380907533/10000000000 : ℝ)*X 1 0+(-506647629/2500000000 : ℝ)*X 1 1+(5113745307/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1544_s1_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((538090739/1000000000 : ℝ)*X 2 0+(2556872737/5000000000 : ℝ)*X 2 1+(-2026590487/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1544_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((847587123/2000000000 : ℝ)*X 0 0+(1878421531/5000000000 : ℝ)*X 0 1+(1192182797/2500000000 : ℝ)*X 0 2+(847587123/2000000000 : ℝ)*X 1 0+(1878421531/5000000000 : ℝ)*X 1 1+(1192182797/2500000000 : ℝ)*X 1 2+(847587123/2000000000 : ℝ)*X 2 0+(1878421531/5000000000 : ℝ)*X 2 1+(1192182797/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1544_s1_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-1797929321/10000000000 : ℝ)*X 0 0+(2559205599/5000000000 : ℝ)*X 0 1+(70981/128000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1544_s1_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((2632772877/5000000000 : ℝ)*X 1 0+(-797473213/5000000000 : ℝ)*X 1 1+(693173811/1250000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1544_s1_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((1053109337/2000000000 : ℝ)*X 2 0+(1386347577/2500000000 : ℝ)*X 2 1+(-159494537/1000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1544_s1_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((21192547/50000000 : ℝ)*X 0 0+(2378955677/5000000000 : ℝ)*X 0 1+(376782857/1000000000 : ℝ)*X 0 2+(21192547/50000000 : ℝ)*X 1 0+(2378955677/5000000000 : ℝ)*X 1 1+(376782857/1000000000 : ℝ)*X 1 2+(21192547/50000000 : ℝ)*X 2 0+(2378955677/5000000000 : ℝ)*X 2 1+(376782857/1000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1544_s1_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (2546251232302021095133351/275000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (90949227/50000000000000 : ℝ)*(base1) + (792016749/50000000000000 : ℝ)*(base19) + (380783397/25000000000000 : ℝ)*(base23) + (91923661/50000000000000 : ℝ)*(upper3) + (23450711/12500000000000 : ℝ)*(upper5) + (163992410175091/10000000000000 : ℝ)*(major0) + (163992410175091/10000000000000 : ℝ)*(major1) + (163992410175091/10000000000000 : ℝ)*(major2) + (229157804720593/10000000000000 : ℝ)*(sp0) + (57289646119049/2500000000000 : ℝ)*(sp1) + (229158590566187/10000000000000 : ℝ)*(sp2) + (988255912277913/100000000000000 : ℝ)*(sp3) + (4781743991/50000000000000 : ℝ)*(sp4) + (4371893479/100000000000000 : ℝ)*(sp7) + (197652093213969/20000000000000 : ℝ)*(f.failure) + (1145793714397729/50000000000000 : ℝ)*(f.sum) + (117468038561/33000000000000000000000000 : ℝ)*base65 + (5592051363513883/1100000000000000000000000000000 : ℝ)*base67 + (857490412086117/1100000000000000000000000000000 : ℝ)*base70 + (6698352826813883/1100000000000000000000000000000 : ℝ)*base71 + (184460833/257812500000000000000000 : ℝ)*base73 + (4172479345913883/1100000000000000000000000000000 : ℝ)*base75 + (6733140744813883/1100000000000000000000000000000 : ℝ)*base77 + (818184272113883/1100000000000000000000000000000 : ℝ)*base79 + (10349226763/8250000000000000000000000 : ℝ)*base82 + (359347/1000000000000000000000 : ℝ)*base90 + (359347/1000000000000000000000 : ℝ)*base92 + (359347/1000000000000000000000 : ℝ)*base94 + (1/100000000000000 : ℝ)*base95 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (18627137091049213907407/1820500000000000000000000000 : ℝ) := by norm_num
    linear_combination (1495376237/100000000000000 : ℝ)*(base19) + (413971153/20000000000000 : ℝ)*(base23) + (25439783/10000000000000 : ℝ)*(upper3) + (18932251/100000000000000 : ℝ)*(lower4) + (336842999/100000000000000 : ℝ)*(upper5) + (209503305560807/12500000000000 : ℝ)*(major0) + (209503305560807/12500000000000 : ℝ)*(major1) + (209503305560807/12500000000000 : ℝ)*(major2) + (8795372131/100000000000000 : ℝ)*(sp1) + (14474963757/100000000000000 : ℝ)*(sp2) + (1171017940519107/50000000000000 : ℝ)*(sp4) + (1171012795144923/50000000000000 : ℝ)*(sp5) + (2342019336218691/100000000000000 : ℝ)*(sp6) + (202003333374407/20000000000000 : ℝ)*(sp7) + (202003333374407/20000000000000 : ℝ)*(f.failure) + (1171017940519107/50000000000000 : ℝ)*(f.sum) + (6835066021403/5461500000000000000000000000 : ℝ)*base66 + (3074395025175077579/455125000000000000000000000000000 : ℝ)*base68 + (73760153292672421/455125000000000000000000000000000 : ℝ)*base69 + (4680212537643202579/455125000000000000000000000000000 : ℝ)*base72 + (3350241757361/5461500000000000000000000000 : ℝ)*base74 + (888943499928297421/455125000000000000000000000000000 : ℝ)*base75 + (758298855140452579/455125000000000000000000000000000 : ℝ)*base78 + (1154120251120672421/455125000000000000000000000000000 : ℝ)*base79 + (32090757177449/10923000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base88 + (1475541/1000000000000000000000 : ℝ)*base90 + (1475541/1000000000000000000000 : ℝ)*base92 + (1475541/1000000000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1544_s1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (82970237/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (6269/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (323/10000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (1753/20000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (9001/50000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1544_s1 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1544_s2_0 (p : ℝ) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-454687911/2500000000 : ℝ)*x 0 + (544835041/1000000000 : ℝ)*x 1 + (520182949/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (454687911/2500000000 : ℝ)^4585 ≤ (11140741019119/100000000000000 : ℝ)^3561 := by
    have hnat : (454687911 : ℕ)^4585*100000000000000^3561 ≤ 11140741019119^3561*2500000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      454687911 2500000000 11140741019119 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (544835041/1000000000 : ℝ)^4585 ≤ (22876811519757/50000000000000 : ℝ)^3561 := by
    have hnat : (544835041 : ℕ)^4585*50000000000000^3561 ≤ 22876811519757^3561*1000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      544835041 1000000000 22876811519757 50000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (520182949/1000000000 : ℝ)^4585 ≤ (43105635932019/100000000000000 : ℝ)^3561 := by
    have hnat : (520182949 : ℕ)^4585*100000000000000^3561 ≤ 43105635932019^3561*1000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      520182949 1000000000 43105635932019 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4585/1024 : ℝ)) 4585 3561 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-454687911/2500000000 : ℝ), (544835041/1000000000 : ℝ), (520182949/1000000000 : ℝ)] ![(11140741019119/100000000000000 : ℝ), (22876811519757/50000000000000 : ℝ), (43105635932019/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-454687911/2500000000 : ℝ)|^4585 ≤ (11140741019119/100000000000000 : ℝ)^3561
        have hw : |(-454687911/2500000000 : ℝ)|=(454687911/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(544835041/1000000000 : ℝ)|^4585 ≤ (22876811519757/50000000000000 : ℝ)^3561
        have hw : |(544835041/1000000000 : ℝ)|=(544835041/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(520182949/1000000000 : ℝ)|^4585 ≤ (43105635932019/100000000000000 : ℝ)^3561
        have hw : |(520182949/1000000000 : ℝ)|=(520182949/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1544_s2_1 (p : ℝ) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1338700599/2500000000 : ℝ)*x 0 + (-972717239/5000000000 : ℝ)*x 1 + (5201829523/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1338700599/2500000000 : ℝ)^4585 ≤ (44744638491827/100000000000000 : ℝ)^3561 := by
    have hnat : (1338700599 : ℕ)^4585*100000000000000^3561 ≤ 44744638491827^3561*2500000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1338700599 2500000000 44744638491827 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (972717239/5000000000 : ℝ)^4585 ≤ (3037431304571/25000000000000 : ℝ)^3561 := by
    have hnat : (972717239 : ℕ)^4585*25000000000000^3561 ≤ 3037431304571^3561*5000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      972717239 5000000000 3037431304571 25000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5201829523/10000000000 : ℝ)^4585 ≤ (43105636284113/100000000000000 : ℝ)^3561 := by
    have hnat : (5201829523 : ℕ)^4585*100000000000000^3561 ≤ 43105636284113^3561*10000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5201829523 10000000000 43105636284113 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4585/1024 : ℝ)) 4585 3561 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1338700599/2500000000 : ℝ), (-972717239/5000000000 : ℝ), (5201829523/10000000000 : ℝ)] ![(44744638491827/100000000000000 : ℝ), (3037431304571/25000000000000 : ℝ), (43105636284113/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1338700599/2500000000 : ℝ)|^4585 ≤ (44744638491827/100000000000000 : ℝ)^3561
        have hw : |(1338700599/2500000000 : ℝ)|=(1338700599/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-972717239/5000000000 : ℝ)|^4585 ≤ (3037431304571/25000000000000 : ℝ)^3561
        have hw : |(-972717239/5000000000 : ℝ)|=(972717239/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5201829523/10000000000 : ℝ)|^4585 ≤ (43105636284113/100000000000000 : ℝ)^3561
        have hw : |(5201829523/10000000000 : ℝ)|=(5201829523/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1544_s2_2 (p : ℝ) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2677401111/5000000000 : ℝ)*x 0 + (5201829527/10000000000 : ℝ)*x 1 + (-389086941/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2677401111/5000000000 : ℝ)^4585 ≤ (44744636619791/100000000000000 : ℝ)^3561 := by
    have hnat : (2677401111 : ℕ)^4585*100000000000000^3561 ≤ 44744636619791^3561*5000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2677401111 5000000000 44744636619791 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5201829527/10000000000 : ℝ)^4585 ≤ (43105636326791/100000000000000 : ℝ)^3561 := by
    have hnat : (5201829527 : ℕ)^4585*100000000000000^3561 ≤ 43105636326791^3561*10000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5201829527 10000000000 43105636326791 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (389086941/2000000000 : ℝ)^4585 ≤ (12149727043621/100000000000000 : ℝ)^3561 := by
    have hnat : (389086941 : ℕ)^4585*100000000000000^3561 ≤ 12149727043621^3561*2000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      389086941 2000000000 12149727043621 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4585/1024 : ℝ)) 4585 3561 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2677401111/5000000000 : ℝ), (5201829527/10000000000 : ℝ), (-389086941/2000000000 : ℝ)] ![(44744636619791/100000000000000 : ℝ), (43105636326791/100000000000000 : ℝ), (12149727043621/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2677401111/5000000000 : ℝ)|^4585 ≤ (44744636619791/100000000000000 : ℝ)^3561
        have hw : |(2677401111/5000000000 : ℝ)|=(2677401111/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5201829527/10000000000 : ℝ)|^4585 ≤ (43105636326791/100000000000000 : ℝ)^3561
        have hw : |(5201829527/10000000000 : ℝ)|=(5201829527/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-389086941/2000000000 : ℝ)|^4585 ≤ (12149727043621/100000000000000 : ℝ)^3561
        have hw : |(-389086941/2000000000 : ℝ)|=(389086941/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1544_s2_3 (p : ℝ) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2126572059/5000000000 : ℝ)*x 0 + (15528373/39062500 : ℝ)*x 1 + (2273448839/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2126572059/5000000000 : ℝ)^4585 ≤ (33261520318801/100000000000000 : ℝ)^3561 := by
    have hnat : (2126572059 : ℕ)^4585*100000000000000^3561 ≤ 33261520318801^3561*5000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2126572059 5000000000 33261520318801 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (15528373/39062500 : ℝ)^4585 ≤ (15245080380601/50000000000000 : ℝ)^3561 := by
    have hnat : (15528373 : ℕ)^4585*50000000000000^3561 ≤ 15245080380601^3561*39062500^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      15528373 39062500 15245080380601 50000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2273448839/5000000000 : ℝ)^4585 ≤ (18124159454097/50000000000000 : ℝ)^3561 := by
    have hnat : (2273448839 : ℕ)^4585*50000000000000^3561 ≤ 18124159454097^3561*5000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2273448839 5000000000 18124159454097 50000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4585/1024 : ℝ)) 4585 3561 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2126572059/5000000000 : ℝ), (15528373/39062500 : ℝ), (2273448839/5000000000 : ℝ)] ![(33261520318801/100000000000000 : ℝ), (15245080380601/50000000000000 : ℝ), (18124159454097/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2126572059/5000000000 : ℝ)|^4585 ≤ (33261520318801/100000000000000 : ℝ)^3561
        have hw : |(2126572059/5000000000 : ℝ)|=(2126572059/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(15528373/39062500 : ℝ)|^4585 ≤ (15245080380601/50000000000000 : ℝ)^3561
        have hw : |(15528373/39062500 : ℝ)|=(15528373/39062500 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2273448839/5000000000 : ℝ)|^4585 ≤ (18124159454097/50000000000000 : ℝ)^3561
        have hw : |(2273448839/5000000000 : ℝ)|=(2273448839/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1544_s2_4 (p : ℝ) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-45469911/250000000 : ℝ)*x 0 + (325207931/625000000 : ℝ)*x 1 + (5446840013/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (45469911/250000000 : ℝ)^4585 ≤ (2228218864667/20000000000000 : ℝ)^3561 := by
    have hnat : (45469911 : ℕ)^4585*20000000000000^3561 ≤ 2228218864667^3561*250000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      45469911 250000000 2228218864667 20000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (325207931/625000000 : ℝ)^4585 ≤ (21560806606129/50000000000000 : ℝ)^3561 := by
    have hnat : (325207931 : ℕ)^4585*50000000000000^3561 ≤ 21560806606129^3561*625000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      325207931 625000000 21560806606129 50000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5446840013/10000000000 : ℝ)^4585 ≤ (45737292458853/100000000000000 : ℝ)^3561 := by
    have hnat : (5446840013 : ℕ)^4585*100000000000000^3561 ≤ 45737292458853^3561*10000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5446840013 10000000000 45737292458853 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4585/1024 : ℝ)) 4585 3561 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-45469911/250000000 : ℝ), (325207931/625000000 : ℝ), (5446840013/10000000000 : ℝ)] ![(2228218864667/20000000000000 : ℝ), (21560806606129/50000000000000 : ℝ), (45737292458853/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-45469911/250000000 : ℝ)|^4585 ≤ (2228218864667/20000000000000 : ℝ)^3561
        have hw : |(-45469911/250000000 : ℝ)|=(45469911/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(325207931/625000000 : ℝ)|^4585 ≤ (21560806606129/50000000000000 : ℝ)^3561
        have hw : |(325207931/625000000 : ℝ)|=(325207931/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5446840013/10000000000 : ℝ)|^4585 ≤ (45737292458853/100000000000000 : ℝ)^3561
        have hw : |(5446840013/10000000000 : ℝ)|=(5446840013/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1544_s2_5 (p : ℝ) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (264489187/500000000 : ℝ)*x 0 + (-1700424113/10000000000 : ℝ)*x 1 + (2723420017/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (264489187/500000000 : ℝ)^4585 ≤ (44046338789589/100000000000000 : ℝ)^3561 := by
    have hnat : (264489187 : ℕ)^4585*100000000000000^3561 ≤ 44046338789589^3561*500000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      264489187 500000000 44046338789589 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1700424113/10000000000 : ℝ)^4585 ≤ (5108184254659/50000000000000 : ℝ)^3561 := by
    have hnat : (1700424113 : ℕ)^4585*50000000000000^3561 ≤ 5108184254659^3561*10000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1700424113 10000000000 5108184254659 50000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2723420017/5000000000 : ℝ)^4585 ≤ (22868646342949/50000000000000 : ℝ)^3561 := by
    have hnat : (2723420017 : ℕ)^4585*50000000000000^3561 ≤ 22868646342949^3561*5000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2723420017 5000000000 22868646342949 50000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4585/1024 : ℝ)) 4585 3561 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(264489187/500000000 : ℝ), (-1700424113/10000000000 : ℝ), (2723420017/5000000000 : ℝ)] ![(44046338789589/100000000000000 : ℝ), (5108184254659/50000000000000 : ℝ), (22868646342949/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(264489187/500000000 : ℝ)|^4585 ≤ (44046338789589/100000000000000 : ℝ)^3561
        have hw : |(264489187/500000000 : ℝ)|=(264489187/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1700424113/10000000000 : ℝ)|^4585 ≤ (5108184254659/50000000000000 : ℝ)^3561
        have hw : |(-1700424113/10000000000 : ℝ)|=(1700424113/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2723420017/5000000000 : ℝ)|^4585 ≤ (22868646342949/50000000000000 : ℝ)^3561
        have hw : |(2723420017/5000000000 : ℝ)|=(2723420017/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1544_s2_6 (p : ℝ) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5289783761/10000000000 : ℝ)*x 0 + (1361710041/2500000000 : ℝ)*x 1 + (-1700423903/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5289783761/10000000000 : ℝ)^4585 ≤ (44046339014733/100000000000000 : ℝ)^3561 := by
    have hnat : (5289783761 : ℕ)^4585*100000000000000^3561 ≤ 44046339014733^3561*10000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5289783761 10000000000 44046339014733 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1361710041/2500000000 : ℝ)^4585 ≤ (45737294091417/100000000000000 : ℝ)^3561 := by
    have hnat : (1361710041 : ℕ)^4585*100000000000000^3561 ≤ 45737294091417^3561*2500000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1361710041 2500000000 45737294091417 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1700423903/10000000000 : ℝ)^4585 ≤ (5108183442397/50000000000000 : ℝ)^3561 := by
    have hnat : (1700423903 : ℕ)^4585*50000000000000^3561 ≤ 5108183442397^3561*10000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1700423903 10000000000 5108183442397 50000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4585/1024 : ℝ)) 4585 3561 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5289783761/10000000000 : ℝ), (1361710041/2500000000 : ℝ), (-1700423903/10000000000 : ℝ)] ![(44046339014733/100000000000000 : ℝ), (45737294091417/100000000000000 : ℝ), (5108183442397/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5289783761/10000000000 : ℝ)|^4585 ≤ (44046339014733/100000000000000 : ℝ)^3561
        have hw : |(5289783761/10000000000 : ℝ)|=(5289783761/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1361710041/2500000000 : ℝ)|^4585 ≤ (45737294091417/100000000000000 : ℝ)^3561
        have hw : |(1361710041/2500000000 : ℝ)|=(1361710041/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1700423903/10000000000 : ℝ)|^4585 ≤ (5108183442397/50000000000000 : ℝ)^3561
        have hw : |(-1700423903/10000000000 : ℝ)|=(1700423903/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1544_s2_7 (p : ℝ) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1063312031/2500000000 : ℝ)*x 0 + (908685169/2000000000 : ℝ)*x 1 + (497345649/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1063312031/2500000000 : ℝ)^4585 ≤ (332625675903/1000000000000 : ℝ)^3561 := by
    have hnat : (1063312031 : ℕ)^4585*1000000000000^3561 ≤ 332625675903^3561*2500000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1063312031 2500000000 332625675903 1000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (908685169/2000000000 : ℝ)^4585 ≤ (36212686006311/100000000000000 : ℝ)^3561 := by
    have hnat : (908685169 : ℕ)^4585*100000000000000^3561 ≤ 36212686006311^3561*2000000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      908685169 2000000000 36212686006311 100000000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (497345649/1250000000 : ℝ)^4585 ≤ (3815593297817/12500000000000 : ℝ)^3561 := by
    have hnat : (497345649 : ℕ)^4585*12500000000000^3561 ≤ 3815593297817^3561*1250000000^4585 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      497345649 1250000000 3815593297817 12500000000000 4585 3561 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4585/1024 : ℝ)) 4585 3561 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1063312031/2500000000 : ℝ), (908685169/2000000000 : ℝ), (497345649/1250000000 : ℝ)] ![(332625675903/1000000000000 : ℝ), (36212686006311/100000000000000 : ℝ), (3815593297817/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1063312031/2500000000 : ℝ)|^4585 ≤ (332625675903/1000000000000 : ℝ)^3561
        have hw : |(1063312031/2500000000 : ℝ)|=(1063312031/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(908685169/2000000000 : ℝ)|^4585 ≤ (36212686006311/100000000000000 : ℝ)^3561
        have hw : |(908685169/2000000000 : ℝ)|=(908685169/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(497345649/1250000000 : ℝ)|^4585 ≤ (3815593297817/12500000000000 : ℝ)^3561
        have hw : |(497345649/1250000000 : ℝ)|=(497345649/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1544_s2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (82970237/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (9001/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (1753/20000 : ℝ)*pair X i i ≤ pair X i h) :
    (1333/12500 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (7943/50000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (9001/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (1753/20000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (9001/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (1753/20000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (9001/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (1753/20000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (9001/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (1753/20000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (9001/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (1753/20000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (9001/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (1753/20000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (1753/20000 : ℝ) ^ (4583/1024 : ℝ) ≤ (927182800962273/50000000000000000000 : ℝ) := by
    have hpowers : (1753/20000 : ℝ)^4583 ≤ (927182800962273/50000000000000000000 : ℝ)^1024 := by
      have hnat : (1753 : ℕ)^4583*50000000000000000000^1024 ≤ 927182800962273^1024*20000^4583 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1753 20000 927182800962273 50000000000000000000 4583 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1753/20000 : ℝ)) (X := (927182800962273/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4583 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (9001/50000 : ℝ) ^ (4583/1024 : ℝ) ≤ (23232399014279369/50000000000000000000 : ℝ) := by
    have hpowers : (9001/50000 : ℝ)^4583 ≤ (23232399014279369/50000000000000000000 : ℝ)^1024 := by
      have hnat : (9001 : ℕ)^4583*50000000000000000000^1024 ≤ 23232399014279369^1024*50000^4583 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        9001 50000 23232399014279369 50000000000000000000 4583 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (9001/50000 : ℝ)) (X := (23232399014279369/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4583 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (25000927182800962273/25000000000000000000 : ℝ) ≤ (1250010358078947/1250000000000000 : ℝ) ^ (4583/1024 : ℝ) := by
    have hpowers : (25000927182800962273/25000000000000000000 : ℝ)^1024 ≤ (1250010358078947/1250000000000000 : ℝ)^4583 := by
      have hnat : (25000927182800962273 : ℕ)^1024*1250000000000000^4583 ≤ 1250010358078947^4583*25000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25000927182800962273 25000000000000000000 1250010358078947 1250000000000000 1024 4583 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1250010358078947/1250000000000000 : ℝ)) (X := (25000927182800962273/25000000000000000000 : ℝ)) (by norm_num) 4583 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (25012079790907620821/25000000000000000000 : ℝ) ≤ (10001079413991791/10000000000000000 : ℝ) ^ (4583/1024 : ℝ) := by
    have hpowers : (25012079790907620821/25000000000000000000 : ℝ)^1024 ≤ (10001079413991791/10000000000000000 : ℝ)^4583 := by
      have hnat : (25012079790907620821 : ℕ)^1024*10000000000000000^4583 ≤ 10001079413991791^4583*25000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25012079790907620821 25000000000000000000 10001079413991791 10000000000000000 1024 4583 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001079413991791/10000000000000000 : ℝ)) (X := (25012079790907620821/25000000000000000000 : ℝ)) (by norm_num) 4583 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (25023232399014279369/25000000000000000000 : ℝ) ≤ (5001037981676003/5000000000000000 : ℝ) ^ (4583/1024 : ℝ) := by
    have hpowers : (25023232399014279369/25000000000000000000 : ℝ)^1024 ≤ (5001037981676003/5000000000000000 : ℝ)^4583 := by
      have hnat : (25023232399014279369 : ℕ)^1024*5000000000000000^4583 ≤ 5001037981676003^4583*25000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25023232399014279369 25000000000000000000 5001037981676003 5000000000000000 1024 4583 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5001037981676003/5000000000000000 : ℝ)) (X := (25023232399014279369/25000000000000000000 : ℝ)) (by norm_num) 4583 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(927182800962273/50000000000000000000 : ℝ) ≤ ((46176647955158649281/46185000000000000000 : ℝ)+2*(199309872043/184740000000000 : ℝ)*(1753/20000 : ℝ))^(4583/1024 : ℝ) := by
    rw [show (46176647955158649281/46185000000000000000 : ℝ)+2*(199309872043/184740000000000 : ℝ)*(1753/20000 : ℝ)=(1250010358078947/1250000000000000 : ℝ) by norm_num, show 1+2*(927182800962273/50000000000000000000 : ℝ)=(25000927182800962273/25000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(23232399014279369/50000000000000000000 : ℝ)+(927182800962273/50000000000000000000 : ℝ) ≤ ((46176647955158649281/46185000000000000000 : ℝ)+(199309872043/184740000000000 : ℝ)*((9001/50000 : ℝ)+(1753/20000 : ℝ)))^(4583/1024 : ℝ) := by
    rw [show (46176647955158649281/46185000000000000000 : ℝ)+(199309872043/184740000000000 : ℝ)*((9001/50000 : ℝ)+(1753/20000 : ℝ))=(10001079413991791/10000000000000000 : ℝ) by norm_num, show 1+(23232399014279369/50000000000000000000 : ℝ)+(927182800962273/50000000000000000000 : ℝ)=(25012079790907620821/25000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(23232399014279369/50000000000000000000 : ℝ) ≤ ((46176647955158649281/46185000000000000000 : ℝ)+2*(199309872043/184740000000000 : ℝ)*(9001/50000 : ℝ))^(4583/1024 : ℝ) := by
    rw [show (46176647955158649281/46185000000000000000 : ℝ)+2*(199309872043/184740000000000 : ℝ)*(9001/50000 : ℝ)=(5001037981676003/5000000000000000 : ℝ) by norm_num, show 1+2*(23232399014279369/50000000000000000000 : ℝ)=(25023232399014279369/25000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (46176647955158649281/46185000000000000000 : ℝ)*(X 1 0+X 2 0)+(199309872043/184740000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4583/1024 : ℝ)) (lo := (1753/20000 : ℝ)) (hi := (9001/50000 : ℝ)) (c := (46176647955158649281/46185000000000000000 : ℝ)) (alpha := (199309872043/184740000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (46176647955158649281/46185000000000000000 : ℝ)*(X 0 1+X 2 1)+(199309872043/184740000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4583/1024 : ℝ)) (lo := (1753/20000 : ℝ)) (hi := (9001/50000 : ℝ)) (c := (46176647955158649281/46185000000000000000 : ℝ)) (alpha := (199309872043/184740000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (46176647955158649281/46185000000000000000 : ℝ)*(X 0 2+X 1 2)+(199309872043/184740000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4583/1024 : ℝ)) (lo := (1753/20000 : ℝ)) (hi := (9001/50000 : ℝ)) (c := (46176647955158649281/46185000000000000000 : ℝ)) (alpha := (199309872043/184740000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-454687911/2500000000 : ℝ)*X 0 0+(544835041/1000000000 : ℝ)*X 0 1+(520182949/1000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1544_s2_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((1338700599/2500000000 : ℝ)*X 1 0+(-972717239/5000000000 : ℝ)*X 1 1+(5201829523/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1544_s2_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((2677401111/5000000000 : ℝ)*X 2 0+(5201829527/10000000000 : ℝ)*X 2 1+(-389086941/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1544_s2_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((2126572059/5000000000 : ℝ)*X 0 0+(15528373/39062500 : ℝ)*X 0 1+(2273448839/5000000000 : ℝ)*X 0 2+(2126572059/5000000000 : ℝ)*X 1 0+(15528373/39062500 : ℝ)*X 1 1+(2273448839/5000000000 : ℝ)*X 1 2+(2126572059/5000000000 : ℝ)*X 2 0+(15528373/39062500 : ℝ)*X 2 1+(2273448839/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1544_s2_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-45469911/250000000 : ℝ)*X 0 0+(325207931/625000000 : ℝ)*X 0 1+(5446840013/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1544_s2_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((264489187/500000000 : ℝ)*X 1 0+(-1700424113/10000000000 : ℝ)*X 1 1+(2723420017/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1544_s2_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5289783761/10000000000 : ℝ)*X 2 0+(1361710041/2500000000 : ℝ)*X 2 1+(-1700423903/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1544_s2_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((1063312031/2500000000 : ℝ)*X 0 0+(908685169/2000000000 : ℝ)*X 0 1+(497345649/1250000000 : ℝ)*X 0 2+(1063312031/2500000000 : ℝ)*X 1 0+(908685169/2000000000 : ℝ)*X 1 1+(497345649/1250000000 : ℝ)*X 1 2+(1063312031/2500000000 : ℝ)*X 2 0+(908685169/2000000000 : ℝ)*X 2 1+(497345649/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1544_s2_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (15155694408551981936063/3079000000000000000000000000 : ℝ) := by norm_num
    linear_combination (148992089/25000000000000 : ℝ)*(base19) + (504987251/100000000000000 : ℝ)*(base23) + (72142001/100000000000000 : ℝ)*(upper3) + (34560331/100000000000000 : ℝ)*(lower4) + (2902924955235889/100000000000000 : ℝ)*(major0) + (2902924955235889/100000000000000 : ℝ)*(major1) + (2902924955235889/100000000000000 : ℝ)*(major2) + (81129263809067/2000000000000 : ℝ)*(sp0) + (1014117966890411/25000000000000 : ℝ)*(sp1) + (253529375363749/6250000000000 : ℝ)*(sp2) + (437343447673537/25000000000000 : ℝ)*(sp3) + (185461533/2000000000000 : ℝ)*(sp4) + (976361383/50000000000000 : ℝ)*(sp6) + (436521461/12500000000000 : ℝ)*(sp7) + (437344320716459/25000000000000 : ℝ)*(f.failure) + (405647246353/10000000000 : ℝ)*(f.sum) + (5797743751777/1847400000000000000000000000 : ℝ)*base66 + (946320517475998603/1539500000000000000000000000000000 : ℝ)*base67 + (10722418115811001397/1539500000000000000000000000000000 : ℝ)*base70 + (4003383380506001397/1539500000000000000000000000000000 : ℝ)*base72 + (7608447271003/9237000000000000000000000000 : ℝ)*base73 + (906460140639998603/1539500000000000000000000000000000 : ℝ)*base75 + (11097566185331001397/1539500000000000000000000000000000 : ℝ)*base78 + (6410176452441998603/1539500000000000000000000000000000 : ℝ)*base79 + (16580629224013/9237000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base87 + (530783/1250000000000000000000 : ℝ)*base89 + (530783/1250000000000000000000 : ℝ)*base91 + (530783/1250000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (1368746028690453784528365219/384875000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (171744119/50000000000000 : ℝ)*(base19) + (519193203/100000000000000 : ℝ)*(base23) + (1646359/4000000000000 : ℝ)*(upper3) + (6228549/12500000000000 : ℝ)*(lower4) + (4616819/20000000000000 : ℝ)*(upper5) + (1469382363620501/50000000000000 : ℝ)*(major0) + (1469382363620501/50000000000000 : ℝ)*(major1) + (1469382363620501/50000000000000 : ℝ)*(major2) + (252765641/5000000000000 : ℝ)*(sp1) + (10360278553/100000000000000 : ℝ)*(sp2) + (2053277042074287/50000000000000 : ℝ)*(sp4) + (821309737069503/20000000000000 : ℝ)*(sp5) + (2053271602338409/50000000000000 : ℝ)*(sp6) + (110685953236799/6250000000000 : ℝ)*(sp7) + (110685953236799/6250000000000 : ℝ)*(f.failure) + (2053277042074287/50000000000000 : ℝ)*(f.sum) + (7277160210193/4618500000000000000000000000 : ℝ)*base66 + (5163693366008580073/769750000000000000000000000000000 : ℝ)*base68 + (2596672727672919927/769750000000000000000000000000000 : ℝ)*base69 + (5544918338764419927/769750000000000000000000000000000 : ℝ)*base71 + (69447231239939/9237000000000000000000000000 : ℝ)*base74 + (4843797045739919927/769750000000000000000000000000000 : ℝ)*base75 + (1626140760495419927/769750000000000000000000000000000 : ℝ)*base77 + (10943058174268830073/769750000000000000000000000000000 : ℝ)*base80 + (14135693604047/9237000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base86 + (1098637/312500000000000000000 : ℝ)*base90 + (1098637/312500000000000000000 : ℝ)*base92 + (1098637/312500000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1544_s2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (82970237/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (9001/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (1753/20000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (1333/12500 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (7943/50000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1544_s2 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1544_b0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (82970237/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (1333/12500 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (7943/50000 : ℝ)*pair X i i := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1544_s0 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_w1544_s1 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_w1544_s2 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  exact h2
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (4583/1024 : ℝ) ≤ p) (hpb : p ≤ (4585/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (82970237/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (1333/12500 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (7943/50000 : ℝ)*pair X i i := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1544_b0 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution

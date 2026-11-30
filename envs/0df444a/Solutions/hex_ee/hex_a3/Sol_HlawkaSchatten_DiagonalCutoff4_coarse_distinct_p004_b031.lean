-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p004_b031
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T16:25:37.400609+00:00
-- url     : https://prove2.me/submissions/7d8526ed-3f52-4191-8a55-99f24e0cef9d

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Theorems.hex_52.hex_67.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_majorant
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
theorem raw_linear_data {p k A : ℝ} (hp : 1 ≤ p) (X : Fin 3 → Fin 3 → ℝ)
    (h : RawFrame p k A X) :
    RawLinearData k A X (fun j => lpNorm p (X j))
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

theorem raw_linear_data_bounds {k A T : ℝ} {X : Fin 3 → Fin 3 → ℝ} {N P : Fin 3 → ℝ}
    (h : RawLinearData k A X N P T) (hA : A ≤ 3) :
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



theorem abs_signValue (b : Bool) : |signValue b|=1 := by
  cases b <;> norm_num [signValue]

theorem abs_signedPair (X : Fin 3 → Fin 3 → ℝ) (signs : Fin 3 → Fin 3 → Bool) (i h : Fin 3) :
    |signedPair X signs i h|=|pair X i h| := by
  simp [signedPair,abs_mul,abs_signValue]

theorem chart_majorant {p k A d a rho alpha beta : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hcorner1 : 1+rho^a ≤ (1+alpha*rho)^a)
    (hcorner2 : 1+2*rho^a ≤ (1+(alpha+beta)*rho)^a)
    (X : Fin 3 → Fin 3 → ℝ) (orders : Fin 3 → Fin 3 → Fin 3)
    (signs : Fin 3 → Fin 3 → Bool) (hX : OrderedChart p k A d X orders signs)
    (i : Fin 3)
    (hratio : signedPair X signs i (orders i 1) ≤ rho*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0)+
      alpha*signedPair X signs i (orders i 1)+beta*signedPair X signs i (orders i 2) := by
  obtain ⟨h2,h21,h10⟩ := hX.ordered i
  have h1 : 0 ≤ signedPair X signs i (orders i 1) := h2.trans h21
  have h0 : 0 ≤ signedPair X signs i (orders i 0) := h1.trans h10
  have hh := ordered_majorant (M := signedPair X signs i (orders i 0))
    (u := signedPair X signs i (orders i 1)) (v := signedPair X signs i (orders i 2)) hp ha hap hrho hrho1 halpha hbeta hcorner1 hcorner2 h0
    (by simpa only [abs_of_nonneg h1,abs_of_nonneg h2] using h21)
    (by simpa only [abs_of_nonneg h1] using hratio)
  have he := HlawkaSchatten.DiagonalRealBundle.lpNorm_eq3 p (pair X i)
    (i := orders i 0) (j := orders i 1) (k := orders i 2)
    ((hX.permutation i).1.ne (by decide)) ((hX.permutation i).1.ne (by decide))
    ((hX.permutation i).1.ne (by decide))
  rw [he]
  calc
    _ ≤ signedPair X signs i (orders i 0)+alpha*|signedPair X signs i (orders i 1)|+
        beta*|signedPair X signs i (orders i 2)| := by
      simpa only [abs_signedPair] using hh
    _ = _ := by rw [abs_of_nonneg h1,abs_of_nonneg h2]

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
theorem collision_support_c304070_s0_0 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (-422728749/2000000000 : ℝ)*x 0 + (-4407004949/10000000000 : ℝ)*x 1 + (-3091277453/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (422728749/2000000000 : ℝ)^133 ≤ (6458779804019/50000000000000 : ℝ)^101 := by
    have hnat : (422728749 : ℕ)^133*50000000000000^101 ≤ 6458779804019^101*2000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      422728749 2000000000 6458779804019 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4407004949/10000000000 : ℝ)^133 ≤ (16996791259451/50000000000000 : ℝ)^101 := by
    have hnat : (4407004949 : ℕ)^133*50000000000000^101 ≤ 16996791259451^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4407004949 10000000000 16996791259451 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3091277453/5000000000 : ℝ)^133 ≤ (53088857860489/100000000000000 : ℝ)^101 := by
    have hnat : (3091277453 : ℕ)^133*100000000000000^101 ≤ 53088857860489^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3091277453 5000000000 53088857860489 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-422728749/2000000000 : ℝ), (-4407004949/10000000000 : ℝ), (-3091277453/5000000000 : ℝ)] ![(6458779804019/50000000000000 : ℝ), (16996791259451/50000000000000 : ℝ), (53088857860489/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-422728749/2000000000 : ℝ)|^133 ≤ (6458779804019/50000000000000 : ℝ)^101
        have hw : |(-422728749/2000000000 : ℝ)|=(422728749/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-4407004949/10000000000 : ℝ)|^133 ≤ (16996791259451/50000000000000 : ℝ)^101
        have hw : |(-4407004949/10000000000 : ℝ)|=(4407004949/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-3091277453/5000000000 : ℝ)|^133 ≤ (53088857860489/100000000000000 : ℝ)^101
        have hw : |(-3091277453/5000000000 : ℝ)|=(3091277453/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304070_s0_1 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (1247620597/2000000000 : ℝ)*x 0 + (2198588041/5000000000 : ℝ)*x 1 + (-511889303/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1247620597/2000000000 : ℝ)^133 ≤ (2148714343659/4000000000000 : ℝ)^101 := by
    have hnat : (1247620597 : ℕ)^133*4000000000000^101 ≤ 2148714343659^101*2000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1247620597 2000000000 2148714343659 4000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2198588041/5000000000 : ℝ)^133 ≤ (8473445455313/25000000000000 : ℝ)^101 := by
    have hnat : (2198588041 : ℕ)^133*25000000000000^101 ≤ 8473445455313^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2198588041 5000000000 8473445455313 25000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (511889303/2500000000 : ℝ)^133 ≤ (6194179788893/50000000000000 : ℝ)^101 := by
    have hnat : (511889303 : ℕ)^133*50000000000000^101 ≤ 6194179788893^101*2500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      511889303 2500000000 6194179788893 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1247620597/2000000000 : ℝ), (2198588041/5000000000 : ℝ), (-511889303/2500000000 : ℝ)] ![(2148714343659/4000000000000 : ℝ), (8473445455313/25000000000000 : ℝ), (6194179788893/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1247620597/2000000000 : ℝ)|^133 ≤ (2148714343659/4000000000000 : ℝ)^101
        have hw : |(1247620597/2000000000 : ℝ)|=(1247620597/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2198588041/5000000000 : ℝ)|^133 ≤ (8473445455313/25000000000000 : ℝ)^101
        have hw : |(2198588041/5000000000 : ℝ)|=(2198588041/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-511889303/2500000000 : ℝ)|^133 ≤ (6194179788893/50000000000000 : ℝ)^101
        have hw : |(-511889303/2500000000 : ℝ)|=(511889303/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304070_s0_6 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (653692219/1250000000 : ℝ)*x 0 + (-2199212067/10000000000 : ℝ)*x 1 + (-5342741891/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (653692219/1250000000 : ℝ)^133 ≤ (2661604818641/6250000000000 : ℝ)^101 := by
    have hnat : (653692219 : ℕ)^133*6250000000000^101 ≤ 2661604818641^101*1250000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      653692219 1250000000 2661604818641 6250000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2199212067/10000000000 : ℝ)^133 ≤ (13610575566743/100000000000000 : ℝ)^101 := by
    have hnat : (2199212067 : ℕ)^133*100000000000000^101 ≤ 13610575566743^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2199212067 10000000000 13610575566743 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5342741891/10000000000 : ℝ)^133 ≤ (21901873662781/50000000000000 : ℝ)^101 := by
    have hnat : (5342741891 : ℕ)^133*50000000000000^101 ≤ 21901873662781^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5342741891 10000000000 21901873662781 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(653692219/1250000000 : ℝ), (-2199212067/10000000000 : ℝ), (-5342741891/10000000000 : ℝ)] ![(2661604818641/6250000000000 : ℝ), (13610575566743/100000000000000 : ℝ), (21901873662781/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(653692219/1250000000 : ℝ)|^133 ≤ (2661604818641/6250000000000 : ℝ)^101
        have hw : |(653692219/1250000000 : ℝ)|=(653692219/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2199212067/10000000000 : ℝ)|^133 ≤ (13610575566743/100000000000000 : ℝ)^101
        have hw : |(-2199212067/10000000000 : ℝ)|=(2199212067/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-5342741891/10000000000 : ℝ)|^133 ≤ (21901873662781/50000000000000 : ℝ)^101
        have hw : |(-5342741891/10000000000 : ℝ)|=(5342741891/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304070_s0_7 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (-1829146481/10000000000 : ℝ)*x 0 + (-241287671/500000000 : ℝ)*x 1 + (-1499499857/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1829146481/10000000000 : ℝ)^133 ≤ (10678381483233/100000000000000 : ℝ)^101 := by
    have hnat : (1829146481 : ℕ)^133*100000000000000^101 ≤ 10678381483233^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1829146481 10000000000 10678381483233 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (241287671/500000000 : ℝ)^133 ≤ (1197177525919/3125000000000 : ℝ)^101 := by
    have hnat : (241287671 : ℕ)^133*3125000000000^101 ≤ 1197177525919^101*500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      241287671 500000000 1197177525919 3125000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1499499857/2500000000 : ℝ)^133 ≤ (51011937674923/100000000000000 : ℝ)^101 := by
    have hnat : (1499499857 : ℕ)^133*100000000000000^101 ≤ 51011937674923^101*2500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1499499857 2500000000 51011937674923 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1829146481/10000000000 : ℝ), (-241287671/500000000 : ℝ), (-1499499857/2500000000 : ℝ)] ![(10678381483233/100000000000000 : ℝ), (1197177525919/3125000000000 : ℝ), (51011937674923/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1829146481/10000000000 : ℝ)|^133 ≤ (10678381483233/100000000000000 : ℝ)^101
        have hw : |(-1829146481/10000000000 : ℝ)|=(1829146481/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-241287671/500000000 : ℝ)|^133 ≤ (1197177525919/3125000000000 : ℝ)^101
        have hw : |(-241287671/500000000 : ℝ)|=(241287671/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1499499857/2500000000 : ℝ)|^133 ≤ (51011937674923/100000000000000 : ℝ)^101
        have hw : |(-1499499857/2500000000 : ℝ)|=(1499499857/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304070_s0_8 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (6204778079/10000000000 : ℝ)*x 0 + (241287671/500000000 : ℝ)*x 1 + (-758754943/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6204778079/10000000000 : ℝ)^133 ≤ (10668057764883/20000000000000 : ℝ)^101 := by
    have hnat : (6204778079 : ℕ)^133*20000000000000^101 ≤ 10668057764883^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6204778079 10000000000 10668057764883 20000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (241287671/500000000 : ℝ)^133 ≤ (1197177525919/3125000000000 : ℝ)^101 := by
    have hnat : (241287671 : ℕ)^133*3125000000000^101 ≤ 1197177525919^101*500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      241287671 500000000 1197177525919 3125000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (758754943/5000000000 : ℝ)^133 ≤ (1043753791447/12500000000000 : ℝ)^101 := by
    have hnat : (758754943 : ℕ)^133*12500000000000^101 ≤ 1043753791447^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      758754943 5000000000 1043753791447 12500000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6204778079/10000000000 : ℝ), (241287671/500000000 : ℝ), (-758754943/5000000000 : ℝ)] ![(10668057764883/20000000000000 : ℝ), (1197177525919/3125000000000 : ℝ), (1043753791447/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6204778079/10000000000 : ℝ)|^133 ≤ (10668057764883/20000000000000 : ℝ)^101
        have hw : |(6204778079/10000000000 : ℝ)|=(6204778079/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(241287671/500000000 : ℝ)|^133 ≤ (1197177525919/3125000000000 : ℝ)^101
        have hw : |(241287671/500000000 : ℝ)|=(241287671/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-758754943/5000000000 : ℝ)|^133 ≤ (1043753791447/12500000000000 : ℝ)^101
        have hw : |(-758754943/5000000000 : ℝ)|=(758754943/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304070_s0_9 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (126775861/312500000 : ℝ)*x 0 + (-4418812267/10000000000 : ℝ)*x 1 + (4545193111/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (126775861/312500000 : ℝ)^133 ≤ (15241146430569/50000000000000 : ℝ)^101 := by
    have hnat : (126775861 : ℕ)^133*50000000000000^101 ≤ 15241146430569^101*312500000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      126775861 312500000 15241146430569 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4418812267/10000000000 : ℝ)^133 ≤ (34113565349031/100000000000000 : ℝ)^101 := by
    have hnat : (4418812267 : ℕ)^133*100000000000000^101 ≤ 34113565349031^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4418812267 10000000000 34113565349031 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4545193111/10000000000 : ℝ)^133 ≤ (35404141772429/100000000000000 : ℝ)^101 := by
    have hnat : (4545193111 : ℕ)^133*100000000000000^101 ≤ 35404141772429^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4545193111 10000000000 35404141772429 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(126775861/312500000 : ℝ), (-4418812267/10000000000 : ℝ), (4545193111/10000000000 : ℝ)] ![(15241146430569/50000000000000 : ℝ), (34113565349031/100000000000000 : ℝ), (35404141772429/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(126775861/312500000 : ℝ)|^133 ≤ (15241146430569/50000000000000 : ℝ)^101
        have hw : |(126775861/312500000 : ℝ)|=(126775861/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-4418812267/10000000000 : ℝ)|^133 ≤ (34113565349031/100000000000000 : ℝ)^101
        have hw : |(-4418812267/10000000000 : ℝ)|=(4418812267/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4545193111/10000000000 : ℝ)|^133 ≤ (35404141772429/100000000000000 : ℝ)^101
        have hw : |(4545193111/10000000000 : ℝ)|=(4545193111/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304070_s0_13 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (253778657/500000000 : ℝ)*x 0 + (-73765747/500000000 : ℝ)*x 1 + (-1499499857/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (253778657/500000000 : ℝ)^133 ≤ (20471206549731/50000000000000 : ℝ)^101 := by
    have hnat : (253778657 : ℕ)^133*50000000000000^101 ≤ 20471206549731^101*500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      253778657 500000000 20471206549731 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (73765747/500000000 : ℝ)^133 ≤ (8045649216463/100000000000000 : ℝ)^101 := by
    have hnat : (73765747 : ℕ)^133*100000000000000^101 ≤ 8045649216463^101*500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      73765747 500000000 8045649216463 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1499499857/2500000000 : ℝ)^133 ≤ (51011937674923/100000000000000 : ℝ)^101 := by
    have hnat : (1499499857 : ℕ)^133*100000000000000^101 ≤ 51011937674923^101*2500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1499499857 2500000000 51011937674923 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(253778657/500000000 : ℝ), (-73765747/500000000 : ℝ), (-1499499857/2500000000 : ℝ)] ![(20471206549731/50000000000000 : ℝ), (8045649216463/100000000000000 : ℝ), (51011937674923/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(253778657/500000000 : ℝ)|^133 ≤ (20471206549731/50000000000000 : ℝ)^101
        have hw : |(253778657/500000000 : ℝ)|=(253778657/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-73765747/500000000 : ℝ)|^133 ≤ (8045649216463/100000000000000 : ℝ)^101
        have hw : |(-73765747/500000000 : ℝ)|=(73765747/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1499499857/2500000000 : ℝ)|^133 ≤ (51011937674923/100000000000000 : ℝ)^101
        have hw : |(-1499499857/2500000000 : ℝ)|=(1499499857/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304070_s0_14 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (-1847307721/10000000000 : ℝ)*x 0 + (-2022044809/5000000000 : ℝ)*x 1 + (-267342663/400000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1847307721/10000000000 : ℝ)^133 ≤ (10818215789347/100000000000000 : ℝ)^101 := by
    have hnat : (1847307721 : ℕ)^133*100000000000000^101 ≤ 10818215789347^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1847307721 10000000000 10818215789347 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2022044809/5000000000 : ℝ)^133 ≤ (6071264166889/20000000000000 : ℝ)^101 := by
    have hnat : (2022044809 : ℕ)^133*20000000000000^101 ≤ 6071264166889^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2022044809 5000000000 6071264166889 20000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (267342663/400000000 : ℝ)^133 ≤ (29412731679159/50000000000000 : ℝ)^101 := by
    have hnat : (267342663 : ℕ)^133*50000000000000^101 ≤ 29412731679159^101*400000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      267342663 400000000 29412731679159 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1847307721/10000000000 : ℝ), (-2022044809/5000000000 : ℝ), (-267342663/400000000 : ℝ)] ![(10818215789347/100000000000000 : ℝ), (6071264166889/20000000000000 : ℝ), (29412731679159/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1847307721/10000000000 : ℝ)|^133 ≤ (10818215789347/100000000000000 : ℝ)^101
        have hw : |(-1847307721/10000000000 : ℝ)|=(1847307721/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2022044809/5000000000 : ℝ)|^133 ≤ (6071264166889/20000000000000 : ℝ)^101
        have hw : |(-2022044809/5000000000 : ℝ)|=(2022044809/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-267342663/400000000 : ℝ)|^133 ≤ (29412731679159/50000000000000 : ℝ)^101
        have hw : |(-267342663/400000000 : ℝ)|=(267342663/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304070_s0_15 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (1630740121/2500000000 : ℝ)*x 0 + (1131607139/2500000000 : ℝ)*x 1 + (-1443373681/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1630740121/2500000000 : ℝ)^133 ≤ (1424278679727/2500000000000 : ℝ)^101 := by
    have hnat : (1630740121 : ℕ)^133*2500000000000^101 ≤ 1424278679727^101*2500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1630740121 2500000000 1424278679727 2500000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1131607139/2500000000 : ℝ)^133 ≤ (35211794569807/100000000000000 : ℝ)^101 := by
    have hnat : (1131607139 : ℕ)^133*100000000000000^101 ≤ 35211794569807^101*2500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1131607139 2500000000 35211794569807 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1443373681/10000000000 : ℝ)^133 ≤ (488566138767/6250000000000 : ℝ)^101 := by
    have hnat : (1443373681 : ℕ)^133*6250000000000^101 ≤ 488566138767^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1443373681 10000000000 488566138767 6250000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1630740121/2500000000 : ℝ), (1131607139/2500000000 : ℝ), (-1443373681/10000000000 : ℝ)] ![(1424278679727/2500000000000 : ℝ), (35211794569807/100000000000000 : ℝ), (488566138767/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1630740121/2500000000 : ℝ)|^133 ≤ (1424278679727/2500000000000 : ℝ)^101
        have hw : |(1630740121/2500000000 : ℝ)|=(1630740121/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1131607139/2500000000 : ℝ)|^133 ≤ (35211794569807/100000000000000 : ℝ)^101
        have hw : |(1131607139/2500000000 : ℝ)|=(1131607139/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1443373681/10000000000 : ℝ)|^133 ≤ (488566138767/6250000000000 : ℝ)^101
        have hw : |(-1443373681/10000000000 : ℝ)|=(1443373681/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304070_s0_16 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (2123380631/5000000000 : ℝ)*x 0 + (-2517463307/5000000000 : ℝ)*x 1 + (927899777/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2123380631/5000000000 : ℝ)^133 ≤ (6475074721867/20000000000000 : ℝ)^101 := by
    have hnat : (2123380631 : ℕ)^133*20000000000000^101 ≤ 6475074721867^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2123380631 5000000000 6475074721867 20000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2517463307/5000000000 : ℝ)^133 ≤ (20255601102387/50000000000000 : ℝ)^101 := by
    have hnat : (2517463307 : ℕ)^133*50000000000000^101 ≤ 20255601102387^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2517463307 5000000000 20255601102387 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (927899777/2500000000 : ℝ)^133 ≤ (27113424170183/100000000000000 : ℝ)^101 := by
    have hnat : (927899777 : ℕ)^133*100000000000000^101 ≤ 27113424170183^101*2500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      927899777 2500000000 27113424170183 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2123380631/5000000000 : ℝ), (-2517463307/5000000000 : ℝ), (927899777/2500000000 : ℝ)] ![(6475074721867/20000000000000 : ℝ), (20255601102387/50000000000000 : ℝ), (27113424170183/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2123380631/5000000000 : ℝ)|^133 ≤ (6475074721867/20000000000000 : ℝ)^101
        have hw : |(2123380631/5000000000 : ℝ)|=(2123380631/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2517463307/5000000000 : ℝ)|^133 ≤ (20255601102387/50000000000000 : ℝ)^101
        have hw : |(-2517463307/5000000000 : ℝ)|=(2517463307/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(927899777/2500000000 : ℝ)|^133 ≤ (27113424170183/100000000000000 : ℝ)^101
        have hw : |(927899777/2500000000 : ℝ)|=(927899777/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304070_s0_20 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (935685621/2000000000 : ℝ)*x 0 + (-327772141/2000000000 : ℝ)*x 1 + (-195670059/312500000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (935685621/2000000000 : ℝ)^133 ≤ (18388537055717/50000000000000 : ℝ)^101 := by
    have hnat : (935685621 : ℕ)^133*50000000000000^101 ≤ 18388537055717^101*2000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      935685621 2000000000 18388537055717 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (327772141/2000000000 : ℝ)^133 ≤ (924025753213/10000000000000 : ℝ)^101 := by
    have hnat : (327772141 : ℕ)^133*10000000000000^101 ≤ 924025753213^101*2000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      327772141 2000000000 924025753213 10000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (195670059/312500000 : ℝ)^133 ≤ (53982668336927/100000000000000 : ℝ)^101 := by
    have hnat : (195670059 : ℕ)^133*100000000000000^101 ≤ 53982668336927^101*312500000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      195670059 312500000 53982668336927 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(935685621/2000000000 : ℝ), (-327772141/2000000000 : ℝ), (-195670059/312500000 : ℝ)] ![(18388537055717/50000000000000 : ℝ), (924025753213/10000000000000 : ℝ), (53982668336927/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(935685621/2000000000 : ℝ)|^133 ≤ (18388537055717/50000000000000 : ℝ)^101
        have hw : |(935685621/2000000000 : ℝ)|=(935685621/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-327772141/2000000000 : ℝ)|^133 ≤ (924025753213/10000000000000 : ℝ)^101
        have hw : |(-327772141/2000000000 : ℝ)|=(327772141/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-195670059/312500000 : ℝ)|^133 ≤ (53982668336927/100000000000000 : ℝ)^101
        have hw : |(-195670059/312500000 : ℝ)|=(195670059/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304070_s0_21 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (-1582846417/10000000000 : ℝ)*x 0 + (-1188316609/2500000000 : ℝ)*x 1 + (-6229438543/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1582846417/10000000000 : ℝ)^133 ≤ (8826644143761/100000000000000 : ℝ)^101 := by
    have hnat : (1582846417 : ℕ)^133*100000000000000^101 ≤ 8826644143761^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1582846417 10000000000 8826644143761 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1188316609/2500000000 : ℝ)^133 ≤ (37553726629331/100000000000000 : ℝ)^101 := by
    have hnat : (1188316609 : ℕ)^133*100000000000000^101 ≤ 37553726629331^101*2500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1188316609 2500000000 37553726629331 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6229438543/10000000000 : ℝ)^133 ≤ (53619629208101/100000000000000 : ℝ)^101 := by
    have hnat : (6229438543 : ℕ)^133*100000000000000^101 ≤ 53619629208101^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6229438543 10000000000 53619629208101 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1582846417/10000000000 : ℝ), (-1188316609/2500000000 : ℝ), (-6229438543/10000000000 : ℝ)] ![(8826644143761/100000000000000 : ℝ), (37553726629331/100000000000000 : ℝ), (53619629208101/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1582846417/10000000000 : ℝ)|^133 ≤ (8826644143761/100000000000000 : ℝ)^101
        have hw : |(-1582846417/10000000000 : ℝ)|=(1582846417/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1188316609/2500000000 : ℝ)|^133 ≤ (37553726629331/100000000000000 : ℝ)^101
        have hw : |(-1188316609/2500000000 : ℝ)|=(1188316609/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-6229438543/10000000000 : ℝ)|^133 ≤ (53619629208101/100000000000000 : ℝ)^101
        have hw : |(-6229438543/10000000000 : ℝ)|=(6229438543/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304070_s0_22 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (1702264299/2500000000 : ℝ)*x 0 + (4070439733/10000000000 : ℝ)*x 1 + (-404940841/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1702264299/2500000000 : ℝ)^133 ≤ (60284220532419/100000000000000 : ℝ)^101 := by
    have hnat : (1702264299 : ℕ)^133*100000000000000^101 ≤ 60284220532419^101*2500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1702264299 2500000000 60284220532419 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4070439733/10000000000 : ℝ)^133 ≤ (3061704934673/10000000000000 : ℝ)^101 := by
    have hnat : (4070439733 : ℕ)^133*10000000000000^101 ≤ 3061704934673^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4070439733 10000000000 3061704934673 10000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (404940841/2500000000 : ℝ)^133 ≤ (9098730103227/100000000000000 : ℝ)^101 := by
    have hnat : (404940841 : ℕ)^133*100000000000000^101 ≤ 9098730103227^101*2500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      404940841 2500000000 9098730103227 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1702264299/2500000000 : ℝ), (4070439733/10000000000 : ℝ), (-404940841/2500000000 : ℝ)] ![(60284220532419/100000000000000 : ℝ), (3061704934673/10000000000000 : ℝ), (9098730103227/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1702264299/2500000000 : ℝ)|^133 ≤ (60284220532419/100000000000000 : ℝ)^101
        have hw : |(1702264299/2500000000 : ℝ)|=(1702264299/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4070439733/10000000000 : ℝ)|^133 ≤ (3061704934673/10000000000000 : ℝ)^101
        have hw : |(4070439733/10000000000 : ℝ)|=(4070439733/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-404940841/2500000000 : ℝ)|^133 ≤ (9098730103227/100000000000000 : ℝ)^101
        have hw : |(-404940841/2500000000 : ℝ)|=(404940841/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304070_s0_23 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (3534470119/10000000000 : ℝ)*x 0 + (-2607688177/5000000000 : ℝ)*x 1 + (844730031/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3534470119/10000000000 : ℝ)^133 ≤ (5084510427857/20000000000000 : ℝ)^101 := by
    have hnat : (3534470119 : ℕ)^133*20000000000000^101 ≤ 5084510427857^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3534470119 10000000000 5084510427857 20000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2607688177/5000000000 : ℝ)^133 ≤ (42433884641701/100000000000000 : ℝ)^101 := by
    have hnat : (2607688177 : ℕ)^133*100000000000000^101 ≤ 42433884641701^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2607688177 5000000000 42433884641701 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (844730031/2000000000 : ℝ)^133 ≤ (32143563206551/100000000000000 : ℝ)^101 := by
    have hnat : (844730031 : ℕ)^133*100000000000000^101 ≤ 32143563206551^101*2000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      844730031 2000000000 32143563206551 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3534470119/10000000000 : ℝ), (-2607688177/5000000000 : ℝ), (844730031/2000000000 : ℝ)] ![(5084510427857/20000000000000 : ℝ), (42433884641701/100000000000000 : ℝ), (32143563206551/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3534470119/10000000000 : ℝ)|^133 ≤ (5084510427857/20000000000000 : ℝ)^101
        have hw : |(3534470119/10000000000 : ℝ)|=(3534470119/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2607688177/5000000000 : ℝ)|^133 ≤ (42433884641701/100000000000000 : ℝ)^101
        have hw : |(-2607688177/5000000000 : ℝ)|=(2607688177/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(844730031/2000000000 : ℝ)|^133 ≤ (32143563206551/100000000000000 : ℝ)^101
        have hw : |(844730031/2000000000 : ℝ)|=(844730031/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304070_s0_27 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (608283431/1000000000 : ℝ)*x 0 + (-1786768517/10000000000 : ℝ)*x 1 + (-4765594443/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (608283431/1000000000 : ℝ)^133 ≤ (12991040359827/25000000000000 : ℝ)^101 := by
    have hnat : (608283431 : ℕ)^133*25000000000000^101 ≤ 12991040359827^101*1000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      608283431 1000000000 12991040359827 25000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1786768517/10000000000 : ℝ)^133 ≤ (2588450344753/25000000000000 : ℝ)^101 := by
    have hnat : (1786768517 : ℕ)^133*25000000000000^101 ≤ 2588450344753^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1786768517 10000000000 2588450344753 25000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4765594443/10000000000 : ℝ)^133 ≤ (7536407432879/20000000000000 : ℝ)^101 := by
    have hnat : (4765594443 : ℕ)^133*20000000000000^101 ≤ 7536407432879^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4765594443 10000000000 7536407432879 20000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(608283431/1000000000 : ℝ), (-1786768517/10000000000 : ℝ), (-4765594443/10000000000 : ℝ)] ![(12991040359827/25000000000000 : ℝ), (2588450344753/25000000000000 : ℝ), (7536407432879/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(608283431/1000000000 : ℝ)|^133 ≤ (12991040359827/25000000000000 : ℝ)^101
        have hw : |(608283431/1000000000 : ℝ)|=(608283431/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1786768517/10000000000 : ℝ)|^133 ≤ (2588450344753/25000000000000 : ℝ)^101
        have hw : |(-1786768517/10000000000 : ℝ)|=(1786768517/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-4765594443/10000000000 : ℝ)|^133 ≤ (7536407432879/20000000000000 : ℝ)^101
        have hw : |(-4765594443/10000000000 : ℝ)|=(4765594443/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304070_s1_0 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (-697194291/2000000000 : ℝ)*x 0 + (-4200521167/10000000000 : ℝ)*x 1 + (-5279647233/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (697194291/2000000000 : ℝ)^133 ≤ (24964192004949/100000000000000 : ℝ)^101 := by
    have hnat : (697194291 : ℕ)^133*100000000000000^101 ≤ 24964192004949^101*2000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      697194291 2000000000 24964192004949 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4200521167/10000000000 : ℝ)^133 ≤ (31911975450823/100000000000000 : ℝ)^101 := by
    have hnat : (4200521167 : ℕ)^133*100000000000000^101 ≤ 31911975450823^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4200521167 10000000000 31911975450823 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5279647233/10000000000 : ℝ)^133 ≤ (1078095813297/2500000000000 : ℝ)^101 := by
    have hnat : (5279647233 : ℕ)^133*2500000000000^101 ≤ 1078095813297^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5279647233 10000000000 1078095813297 2500000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-697194291/2000000000 : ℝ), (-4200521167/10000000000 : ℝ), (-5279647233/10000000000 : ℝ)] ![(24964192004949/100000000000000 : ℝ), (31911975450823/100000000000000 : ℝ), (1078095813297/2500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-697194291/2000000000 : ℝ)|^133 ≤ (24964192004949/100000000000000 : ℝ)^101
        have hw : |(-697194291/2000000000 : ℝ)|=(697194291/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-4200521167/10000000000 : ℝ)|^133 ≤ (31911975450823/100000000000000 : ℝ)^101
        have hw : |(-4200521167/10000000000 : ℝ)|=(4200521167/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-5279647233/10000000000 : ℝ)|^133 ≤ (1078095813297/2500000000000 : ℝ)^101
        have hw : |(-5279647233/10000000000 : ℝ)|=(5279647233/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304070_s1_1 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (329856827/625000000 : ℝ)*x 0 + (4203323377/10000000000 : ℝ)*x 1 + (-3485208651/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (329856827/625000000 : ℝ)^133 ≤ (43102988993211/100000000000000 : ℝ)^101 := by
    have hnat : (329856827 : ℕ)^133*100000000000000^101 ≤ 43102988993211^101*625000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      329856827 625000000 43102988993211 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4203323377/10000000000 : ℝ)^133 ≤ (7985003044969/25000000000000 : ℝ)^101 := by
    have hnat : (4203323377 : ℕ)^133*25000000000000^101 ≤ 7985003044969^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4203323377 10000000000 7985003044969 25000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3485208651/10000000000 : ℝ)^133 ≤ (49913997619/200000000000 : ℝ)^101 := by
    have hnat : (3485208651 : ℕ)^133*200000000000^101 ≤ 49913997619^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3485208651 10000000000 49913997619 200000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(329856827/625000000 : ℝ), (4203323377/10000000000 : ℝ), (-3485208651/10000000000 : ℝ)] ![(43102988993211/100000000000000 : ℝ), (7985003044969/25000000000000 : ℝ), (49913997619/200000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(329856827/625000000 : ℝ)|^133 ≤ (43102988993211/100000000000000 : ℝ)^101
        have hw : |(329856827/625000000 : ℝ)|=(329856827/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4203323377/10000000000 : ℝ)|^133 ≤ (7985003044969/25000000000000 : ℝ)^101
        have hw : |(4203323377/10000000000 : ℝ)|=(4203323377/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-3485208651/10000000000 : ℝ)|^133 ≤ (49913997619/200000000000 : ℝ)^101
        have hw : |(-3485208651/10000000000 : ℝ)|=(3485208651/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304070_s1_2 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (4060069283/10000000000 : ℝ)*x 0 + (-4892296791/10000000000 : ℝ)*x 1 + (4056474739/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4060069283/10000000000 : ℝ)^133 ≤ (15257186021663/50000000000000 : ℝ)^101 := by
    have hnat : (4060069283 : ℕ)^133*50000000000000^101 ≤ 15257186021663^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4060069283 10000000000 15257186021663 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4892296791/10000000000 : ℝ)^133 ≤ (19503412955591/50000000000000 : ℝ)^101 := by
    have hnat : (4892296791 : ℕ)^133*50000000000000^101 ≤ 19503412955591^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4892296791 10000000000 19503412955591 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4056474739/10000000000 : ℝ)^133 ≤ (3809850252639/12500000000000 : ℝ)^101 := by
    have hnat : (4056474739 : ℕ)^133*12500000000000^101 ≤ 3809850252639^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4056474739 10000000000 3809850252639 12500000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4060069283/10000000000 : ℝ), (-4892296791/10000000000 : ℝ), (4056474739/10000000000 : ℝ)] ![(15257186021663/50000000000000 : ℝ), (19503412955591/50000000000000 : ℝ), (3809850252639/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4060069283/10000000000 : ℝ)|^133 ≤ (15257186021663/50000000000000 : ℝ)^101
        have hw : |(4060069283/10000000000 : ℝ)|=(4060069283/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-4892296791/10000000000 : ℝ)|^133 ≤ (19503412955591/50000000000000 : ℝ)^101
        have hw : |(-4892296791/10000000000 : ℝ)|=(4892296791/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4056474739/10000000000 : ℝ)|^133 ≤ (3809850252639/12500000000000 : ℝ)^101
        have hw : |(4056474739/10000000000 : ℝ)|=(4056474739/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304070_s1_6 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (290513757/625000000 : ℝ)*x 0 + (-1850989833/5000000000 : ℝ)*x 1 + (-2326514487/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (290513757/625000000 : ℝ)^133 ≤ (4558086671883/12500000000000 : ℝ)^101 := by
    have hnat : (290513757 : ℕ)^133*12500000000000^101 ≤ 4558086671883^101*625000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      290513757 625000000 4558086671883 12500000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1850989833/5000000000 : ℝ)^133 ≤ (27020927733177/100000000000000 : ℝ)^101 := by
    have hnat : (1850989833 : ℕ)^133*100000000000000^101 ≤ 27020927733177^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1850989833 5000000000 27020927733177 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2326514487/5000000000 : ℝ)^133 ≤ (3651437886953/10000000000000 : ℝ)^101 := by
    have hnat : (2326514487 : ℕ)^133*10000000000000^101 ≤ 3651437886953^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2326514487 5000000000 3651437886953 10000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(290513757/625000000 : ℝ), (-1850989833/5000000000 : ℝ), (-2326514487/5000000000 : ℝ)] ![(4558086671883/12500000000000 : ℝ), (27020927733177/100000000000000 : ℝ), (3651437886953/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(290513757/625000000 : ℝ)|^133 ≤ (4558086671883/12500000000000 : ℝ)^101
        have hw : |(290513757/625000000 : ℝ)|=(290513757/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1850989833/5000000000 : ℝ)|^133 ≤ (27020927733177/100000000000000 : ℝ)^101
        have hw : |(-1850989833/5000000000 : ℝ)|=(1850989833/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2326514487/5000000000 : ℝ)|^133 ≤ (3651437886953/10000000000000 : ℝ)^101
        have hw : |(-2326514487/5000000000 : ℝ)|=(2326514487/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c304070 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, false], ![true, true, false]]) : False := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (76617/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (76617/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (76617/100000 : ℝ)*P 1 ≤ ((-1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (76617/100000 : ℝ)*P 1 ≤ ((-1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((-1 : ℝ)*(X 0 0+X 2 0)) ∧ ((-1 : ℝ)*(X 0 0+X 2 0)) ≤ ((-1 : ℝ)*(X 0 2+X 2 2)) ∧ ((-1 : ℝ)*(X 0 2+X 2 2)) ≤ ((-1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((-1 : ℝ)*pair X 1 0) ∧ ((-1 : ℝ)*pair X 1 0) ≤ ((-1 : ℝ)*pair X 1 2) ∧ ((-1 : ℝ)*pair X 1 2) ≤ ((-1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (76617/100000 : ℝ)*P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (76617/100000 : ℝ)*P 2 ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((1 : ℝ)*(X 0 1+X 1 1)) ∧ ((1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((1 : ℝ)*pair X 2 1) ∧ ((1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base1 : ((1 : ℝ)*N 0+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have base3 : ((1 : ℝ)*N 1+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have base22 : ((-1 : ℝ)*X 2 1+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 1).1]
  have base25 : ((1 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 2).2]
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base49 : ((1 : ℝ)*X 0 0+(1 : ℝ)*X 2 0) ≤ (0 : ℝ) := by
    linarith only [order1.1]
  have base54 : ((-1 : ℝ)*N 2+(1 : ℝ)*P 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
  have base59 : ((-1 : ℝ)*X 0 1+(-1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
    linarith only [order2.1]
  have base62 : ((-1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).1]
  have base63 : ((1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).2]
  have base64 : ((-1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).1]
  have base65 : ((1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).2]
  have base66 : ((-1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).1]
  have base67 : ((1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).2]
  have base68 : ((-1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).1]
  have base69 : ((1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).2]
  have base70 : ((-1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).1]
  have base71 : ((1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).2]
  have base72 : ((-1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).1]
  have base73 : ((1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).2]
  have base74 : ((-1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).1]
  have base75 : ((1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).2]
  have base76 : ((-1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).1]
  have base77 : ((1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).2]
  have base78 : ((-1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).1]
  have base79 : ((1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).2]
  have base80 : ((-1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).1]
  have base81 : ((1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).2]
  have base82 : ((-1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).1]
  have base83 : ((1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).2]
  have base84 : ((-1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).1]
  have base85 : ((1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).2]
  have base86 : ((-1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).1]
  have base87 : ((1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).2]
  have base88 : ((-1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).1]
  have base89 : ((1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).2]
  have base90 : ((-1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).1]
  have base91 : ((1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).2]
  have base92 : ((-1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.1]
  have base93 : ((1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.2]
  have s0_pow0 : (1 : ℝ) ^ (33/8 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^33 ≤ (1 : ℝ)^8 := by
      have hnat : (1 : ℕ)^33*1^8 ≤ 1^8*1^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s0_corner0a : (2 : ℝ) ≤ (2365957637479293/2000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (2 : ℝ)^8 ≤ (2365957637479293/2000000000000000 : ℝ)^33 := by
      have hnat : (2 : ℕ)^8*2000000000000000^33 ≤ 2365957637479293^33*1^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 2365957637479293 2000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2365957637479293/2000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s0_corner0b : (3 : ℝ) ≤ (2610332041891033/2000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (3 : ℝ)^8 ≤ (2610332041891033/2000000000000000 : ℝ)^33 := by
      have hnat : (3 : ℕ)^8*2000000000000000^33 ≤ 2610332041891033^33*1^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 2610332041891033 2000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2610332041891033/2000000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s0_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(365957637479293/2000000000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(12218720220587/100000000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (1 : ℝ)) (alpha := (365957637479293/2000000000000000 : ℝ)) (beta := (12218720220587/100000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow0,s0_corner0a]) (by linarith only [s0_pow0,s0_corner0b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, false], ![true, true, false]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (1 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order0.2.2])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(365957637479293/2000000000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(12218720220587/100000000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s0_pow1 : (1 : ℝ) ^ (33/8 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^33 ≤ (1 : ℝ)^8 := by
      have hnat : (1 : ℕ)^33*1^8 ≤ 1^8*1^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s0_corner1a : (2 : ℝ) ≤ (2365957637479293/2000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (2 : ℝ)^8 ≤ (2365957637479293/2000000000000000 : ℝ)^33 := by
      have hnat : (2 : ℕ)^8*2000000000000000^33 ≤ 2365957637479293^33*1^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 2365957637479293 2000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2365957637479293/2000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s0_corner1b : (3 : ℝ) ≤ (2610332041891033/2000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (3 : ℝ)^8 ≤ (2610332041891033/2000000000000000 : ℝ)^33 := by
      have hnat : (3 : ℕ)^8*2000000000000000^33 ≤ 2610332041891033^33*1^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 2610332041891033 2000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2610332041891033/2000000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s0_1 : P 1 ≤ ((-1 : ℝ)*(X 0 1+X 2 1))+(365957637479293/2000000000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2))+(12218720220587/100000000000000 : ℝ)*((-1 : ℝ)*(X 0 0+X 2 0)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (1 : ℝ)) (alpha := (365957637479293/2000000000000000 : ℝ)) (beta := (12218720220587/100000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow1,s0_corner1a]) (by linarith only [s0_pow1,s0_corner1b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, false], ![true, true, false]] hX 1 (by
        change ((-1 : ℝ)*pair X 1 2) ≤ (1 : ℝ)*((-1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order1.2.2])
    change lpNorm p (pair X 1) ≤ ((-1 : ℝ)*pair X 1 1)+(365957637479293/2000000000000000 : ℝ)*((-1 : ℝ)*pair X 1 2)+(12218720220587/100000000000000 : ℝ)*((-1 : ℝ)*pair X 1 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s0_pow2 : (1 : ℝ) ^ (33/8 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^33 ≤ (1 : ℝ)^8 := by
      have hnat : (1 : ℕ)^33*1^8 ≤ 1^8*1^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s0_corner2a : (2 : ℝ) ≤ (2365957637479293/2000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (2 : ℝ)^8 ≤ (2365957637479293/2000000000000000 : ℝ)^33 := by
      have hnat : (2 : ℕ)^8*2000000000000000^33 ≤ 2365957637479293^33*1^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 2365957637479293 2000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2365957637479293/2000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s0_corner2b : (3 : ℝ) ≤ (2610332041891033/2000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (3 : ℝ)^8 ≤ (2610332041891033/2000000000000000 : ℝ)^33 := by
      have hnat : (3 : ℕ)^8*2000000000000000^33 ≤ 2610332041891033^33*1^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 2610332041891033 2000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2610332041891033/2000000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s0_2 : P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2))+(365957637479293/2000000000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(12218720220587/100000000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (1 : ℝ)) (alpha := (365957637479293/2000000000000000 : ℝ)) (beta := (12218720220587/100000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow2,s0_corner2a]) (by linarith only [s0_pow2,s0_corner2b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, false], ![true, true, false]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (1 : ℝ)*((-1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order2.2.2])
    change lpNorm p (pair X 2) ≤ ((-1 : ℝ)*pair X 2 2)+(365957637479293/2000000000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(12218720220587/100000000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s0_0 : ((-422728749/2000000000 : ℝ)*X 0 0+(-4407004949/10000000000 : ℝ)*X 0 1+(-3091277453/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304070_s0_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_1 : ((1247620597/2000000000 : ℝ)*X 1 0+(2198588041/5000000000 : ℝ)*X 1 1+(-511889303/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304070_s0_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_6 : ((653692219/1250000000 : ℝ)*X 0 0+(-2199212067/10000000000 : ℝ)*X 0 1+(-5342741891/10000000000 : ℝ)*X 0 2+(653692219/1250000000 : ℝ)*X 1 0+(-2199212067/10000000000 : ℝ)*X 1 1+(-5342741891/10000000000 : ℝ)*X 1 2+(653692219/1250000000 : ℝ)*X 2 0+(-2199212067/10000000000 : ℝ)*X 2 1+(-5342741891/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304070_s0_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_7 : ((-1829146481/10000000000 : ℝ)*X 0 0+(-241287671/500000000 : ℝ)*X 0 1+(-1499499857/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304070_s0_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_8 : ((6204778079/10000000000 : ℝ)*X 1 0+(241287671/500000000 : ℝ)*X 1 1+(-758754943/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304070_s0_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_9 : ((126775861/312500000 : ℝ)*X 2 0+(-4418812267/10000000000 : ℝ)*X 2 1+(4545193111/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304070_s0_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_13 : ((253778657/500000000 : ℝ)*X 0 0+(-73765747/500000000 : ℝ)*X 0 1+(-1499499857/2500000000 : ℝ)*X 0 2+(253778657/500000000 : ℝ)*X 1 0+(-73765747/500000000 : ℝ)*X 1 1+(-1499499857/2500000000 : ℝ)*X 1 2+(253778657/500000000 : ℝ)*X 2 0+(-73765747/500000000 : ℝ)*X 2 1+(-1499499857/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304070_s0_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_14 : ((-1847307721/10000000000 : ℝ)*X 0 0+(-2022044809/5000000000 : ℝ)*X 0 1+(-267342663/400000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304070_s0_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_15 : ((1630740121/2500000000 : ℝ)*X 1 0+(1131607139/2500000000 : ℝ)*X 1 1+(-1443373681/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304070_s0_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_16 : ((2123380631/5000000000 : ℝ)*X 2 0+(-2517463307/5000000000 : ℝ)*X 2 1+(927899777/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304070_s0_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_20 : ((935685621/2000000000 : ℝ)*X 0 0+(-327772141/2000000000 : ℝ)*X 0 1+(-195670059/312500000 : ℝ)*X 0 2+(935685621/2000000000 : ℝ)*X 1 0+(-327772141/2000000000 : ℝ)*X 1 1+(-195670059/312500000 : ℝ)*X 1 2+(935685621/2000000000 : ℝ)*X 2 0+(-327772141/2000000000 : ℝ)*X 2 1+(-195670059/312500000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304070_s0_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_21 : ((-1582846417/10000000000 : ℝ)*X 0 0+(-1188316609/2500000000 : ℝ)*X 0 1+(-6229438543/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304070_s0_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_22 : ((1702264299/2500000000 : ℝ)*X 1 0+(4070439733/10000000000 : ℝ)*X 1 1+(-404940841/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304070_s0_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_23 : ((3534470119/10000000000 : ℝ)*X 2 0+(-2607688177/5000000000 : ℝ)*X 2 1+(844730031/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304070_s0_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_27 : ((608283431/1000000000 : ℝ)*X 0 0+(-1786768517/10000000000 : ℝ)*X 0 1+(-4765594443/10000000000 : ℝ)*X 0 2+(608283431/1000000000 : ℝ)*X 1 0+(-1786768517/10000000000 : ℝ)*X 1 1+(-4765594443/10000000000 : ℝ)*X 1 2+(608283431/1000000000 : ℝ)*X 2 0+(-1786768517/10000000000 : ℝ)*X 2 1+(-4765594443/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304070_s0_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s0_0 : (0 : ℝ) ≤ ((17873/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(17873/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (885506676585990503637/125000000000000000000000000 : ℝ) := by norm_num
    linear_combination (39174512661/250000000000 : ℝ)*(base1) + (8239582473/40000000000 : ℝ)*(base3) + (1129755665693/500000000000 : ℝ)*(base39) + (38828848179/40000000000 : ℝ)*(base59) + (929184487923/125000000000 : ℝ)*(major_s0_0) + (929184487923/125000000000 : ℝ)*(major_s0_1) + (929184487923/125000000000 : ℝ)*(major_s0_2) + (27384453/1000000000000 : ℝ)*(sp_s0_1) + (46170511/1000000000000 : ℝ)*(sp_s0_6) + (2530606298527/250000000000 : ℝ)*(sp_s0_7) + (5085945531517/500000000000 : ℝ)*(sp_s0_8) + (9965928885663/1000000000000 : ℝ)*(sp_s0_9) + (453828677677/100000000000 : ℝ)*(sp_s0_13) + (201742199/1000000000000 : ℝ)*(sp_s0_21) + (19604082239/4000000000 : ℝ)*(f.failure) + (9965928885663/1000000000000 : ℝ)*(f.sum) + (4420331862581/250000000000000000000000000 : ℝ)*base62 + (5828550172051/12500000000000000000000000 : ℝ)*base65 + (103396532471561/250000000000000000000000000 : ℝ)*base67 + (8859102996561/250000000000000000000000000 : ℝ)*base68 + (84616935769459/250000000000000000000000000 : ℝ)*base71 + (6853751247051/12500000000000000000000000 : ℝ)*base73 + (5046917530801/12500000000000000000000000 : ℝ)*base74 + (94276922528439/250000000000000000000000000 : ℝ)*base77 + (60455135037581/250000000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base82 + (1/50000000000000 : ℝ)*base87 + (1/50000000000000 : ℝ)*base89 + (1/50000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s0_1 : (0 : ℝ) ≤ ((-26961/100000 : ℝ)*X 0 1+(1 : ℝ)*X 0 2+(-26961/100000 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (2047782964245597531693/500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (2156222711541/1000000000000 : ℝ)*(base39) + (1537943168561/1000000000000 : ℝ)*(base59) + (3971321994647/500000000000 : ℝ)*(major_s0_0) + (3971321994647/500000000000 : ℝ)*(major_s0_1) + (3971321994647/500000000000 : ℝ)*(major_s0_2) + (19261511/500000000000 : ℝ)*(sp_s0_0) + (8317839/250000000000 : ℝ)*(sp_s0_1) + (9455221/1000000000000 : ℝ)*(sp_s0_9) + (4585899/250000000000 : ℝ)*(sp_s0_13) + (5324262057051/500000000000 : ℝ)*(sp_s0_14) + (1331062539219/125000000000 : ℝ)*(sp_s0_15) + (10648553181903/1000000000000 : ℝ)*(sp_s0_16) + (2618352816339/500000000000 : ℝ)*(sp_s0_20) + (1815751/62500000000 : ℝ)*(sp_s0_22) + (2618361988137/500000000000 : ℝ)*(f.failure) + (2662140659281/250000000000 : ℝ)*(f.sum) + (125516314411209/1000000000000000000000000000 : ℝ)*base62 + (7798028917789/50000000000000000000000000 : ℝ)*base65 + (46364654055429/1000000000000000000000000000 : ℝ)*base67 + (30631179944571/1000000000000000000000000000 : ℝ)*base69 + (302423503100351/1000000000000000000000000000 : ℝ)*base71 + (4513680997789/50000000000000000000000000 : ℝ)*base73 + (1562259237789/50000000000000000000000000 : ℝ)*base74 + (59387612755429/1000000000000000000000000000 : ℝ)*base76 + (214086954311209/1000000000000000000000000000 : ℝ)*base79 + (1883/6250000000000000 : ℝ)*base87 + (1883/6250000000000000 : ℝ)*base89 + (1883/6250000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s0_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-25663/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-25663/100000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (6540224193639461340537/500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (238903083031/100000000000 : ℝ)*(base39) + (11077726403/500000000000 : ℝ)*(base49) + (468672422051/500000000000 : ℝ)*(base59) + (3818249039477/500000000000 : ℝ)*(major_s0_0) + (3818249039477/500000000000 : ℝ)*(major_s0_1) + (3818249039477/500000000000 : ℝ)*(major_s0_2) + (5260063/62500000000 : ℝ)*(sp_s0_6) + (179597569/500000000000 : ℝ)*(sp_s0_7) + (2397723/125000000000 : ℝ)*(sp_s0_15) + (29682567/500000000000 : ℝ)*(sp_s0_16) + (10237755974791/1000000000000 : ℝ)*(sp_s0_21) + (2047619197629/200000000000 : ℝ)*(sp_s0_22) + (2047611160959/200000000000 : ℝ)*(sp_s0_23) + (39334316147/7812500000 : ℝ)*(sp_s0_27) + (201395065113/40000000000 : ℝ)*(f.failure) + (10238115169929/1000000000000 : ℝ)*(f.sum) + (138271729689781/1000000000000000000000000000 : ℝ)*base63 + (14820677667001/50000000000000000000000000 : ℝ)*base64 + (234868707749761/1000000000000000000000000000 : ℝ)*base66 + (285553141849761/1000000000000000000000000000 : ℝ)*base69 + (346828428790259/1000000000000000000000000000 : ℝ)*base70 + (33232507387001/50000000000000000000000000 : ℝ)*base72 + (4026235442001/50000000000000000000000000 : ℝ)*base75 + (80966361550239/1000000000000000000000000000 : ℝ)*base76 + (675496912889781/1000000000000000000000000000 : ℝ)*base78 + (367/500000000000000 : ℝ)*base87 + (367/500000000000000 : ℝ)*base89 + (367/500000000000000 : ℝ)*base91 + (1/1000000000000 : ℝ)*base92 + hcertificate_margin
  have s1_pow0 : (17873/100000 : ℝ) ^ (33/8 : ℝ) ≤ (82283830971403279/100000000000000000000 : ℝ) := by
    have hpowers : (17873/100000 : ℝ)^33 ≤ (82283830971403279/100000000000000000000 : ℝ)^8 := by
      have hnat : (17873 : ℕ)^33*100000000000000000000^8 ≤ 82283830971403279^8*100000^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        17873 100000 82283830971403279 100000000000000000000 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (17873/100000 : ℝ)) (X := (82283830971403279/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s1_corner0a : (100082283830971403279/100000000000000000000 : ℝ) ≤ (2500498534527311/2500000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (100082283830971403279/100000000000000000000 : ℝ)^8 ≤ (2500498534527311/2500000000000000 : ℝ)^33 := by
      have hnat : (100082283830971403279 : ℕ)^8*2500000000000000^33 ≤ 2500498534527311^33*100000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100082283830971403279 100000000000000000000 2500498534527311 2500000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2500498534527311/2500000000000000 : ℝ)) (X := (100082283830971403279/100000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s1_corner0b : (50082283830971403279/50000000000000000000 : ℝ) ≤ (5001993517278197/5000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (50082283830971403279/50000000000000000000 : ℝ)^8 ≤ (5001993517278197/5000000000000000 : ℝ)^33 := by
      have hnat : (50082283830971403279 : ℕ)^8*5000000000000000^33 ≤ 5001993517278197^33*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50082283830971403279 50000000000000000000 5001993517278197 5000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5001993517278197/5000000000000000 : ℝ)) (X := (50082283830971403279/50000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s1_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(498534527311/446825000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(39857928943/35746000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (17873/100000 : ℝ)) (alpha := (498534527311/446825000000000 : ℝ)) (beta := (39857928943/35746000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow0,s1_corner0a]) (by linarith only [s1_pow0,s1_corner0b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, false], ![true, true, false]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (17873/100000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(498534527311/446825000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(39857928943/35746000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow1 : (26961/100000 : ℝ) ^ (33/8 : ℝ) ≤ (448524308379168397/100000000000000000000 : ℝ) := by
    have hpowers : (26961/100000 : ℝ)^33 ≤ (448524308379168397/100000000000000000000 : ℝ)^8 := by
      have hnat : (26961 : ℕ)^33*100000000000000000000^8 ≤ 448524308379168397^8*100000^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        26961 100000 448524308379168397 100000000000000000000 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (26961/100000 : ℝ)) (X := (448524308379168397/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s1_corner1a : (100448524308379168397/100000000000000000000 : ℝ) ≤ (200217097833529/200000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (100448524308379168397/100000000000000000000 : ℝ)^8 ≤ (200217097833529/200000000000000 : ℝ)^33 := by
      have hnat : (100448524308379168397 : ℕ)^8*200000000000000^33 ≤ 200217097833529^33*100000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100448524308379168397 100000000000000000000 200217097833529 200000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (200217097833529/200000000000000 : ℝ)) (X := (100448524308379168397/100000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s1_corner1b : (50448524308379168397/50000000000000000000 : ℝ) ≤ (2505418281488867/2500000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (50448524308379168397/50000000000000000000 : ℝ)^8 ≤ (2505418281488867/2500000000000000 : ℝ)^33 := by
      have hnat : (50448524308379168397 : ℕ)^8*2500000000000000^33 ≤ 2505418281488867^33*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50448524308379168397 50000000000000000000 2505418281488867 2500000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2505418281488867/2500000000000000 : ℝ)) (X := (50448524308379168397/50000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s1_1 : P 1 ≤ ((-1 : ℝ)*(X 0 1+X 2 1))+(217097833529/53922000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2))+(1803039046503/449350000000000 : ℝ)*((-1 : ℝ)*(X 0 0+X 2 0)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (26961/100000 : ℝ)) (alpha := (217097833529/53922000000000 : ℝ)) (beta := (1803039046503/449350000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow1,s1_corner1a]) (by linarith only [s1_pow1,s1_corner1b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, false], ![true, true, false]] hX 1 (by
        change ((-1 : ℝ)*pair X 1 2) ≤ (26961/100000 : ℝ)*((-1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_1])
    change lpNorm p (pair X 1) ≤ ((-1 : ℝ)*pair X 1 1)+(217097833529/53922000000000 : ℝ)*((-1 : ℝ)*pair X 1 2)+(1803039046503/449350000000000 : ℝ)*((-1 : ℝ)*pair X 1 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow2 : (25663/100000 : ℝ) ^ (33/8 : ℝ) ≤ (365925878213626567/100000000000000000000 : ℝ) := by
    have hpowers : (25663/100000 : ℝ)^33 ≤ (365925878213626567/100000000000000000000 : ℝ)^8 := by
      have hnat : (25663 : ℕ)^33*100000000000000000000^8 ≤ 365925878213626567^8*100000^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25663 100000 365925878213626567 100000000000000000000 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (25663/100000 : ℝ)) (X := (365925878213626567/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s1_corner2a : (100365925878213626567/100000000000000000000 : ℝ) ≤ (5004429330414947/5000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (100365925878213626567/100000000000000000000 : ℝ)^8 ≤ (5004429330414947/5000000000000000 : ℝ)^33 := by
      have hnat : (100365925878213626567 : ℕ)^8*5000000000000000^33 ≤ 5004429330414947^33*100000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100365925878213626567 100000000000000000000 5004429330414947 5000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5004429330414947/5000000000000000 : ℝ)) (X := (100365925878213626567/100000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s1_corner2b : (50365925878213626567/50000000000000000000 : ℝ) ≤ (10017692887204551/10000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (50365925878213626567/50000000000000000000 : ℝ)^8 ≤ (10017692887204551/10000000000000000 : ℝ)^33 := by
      have hnat : (50365925878213626567 : ℕ)^8*10000000000000000^33 ≤ 10017692887204551^33*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50365925878213626567 50000000000000000000 10017692887204551 10000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10017692887204551/10000000000000000 : ℝ)) (X := (50365925878213626567/50000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s1_2 : P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2))+(4429330414947/1283150000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(8834226374657/2566300000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (25663/100000 : ℝ)) (alpha := (4429330414947/1283150000000000 : ℝ)) (beta := (8834226374657/2566300000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow2,s1_corner2a]) (by linarith only [s1_pow2,s1_corner2b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, false], ![true, true, false]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (25663/100000 : ℝ)*((-1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_2])
    change lpNorm p (pair X 2) ≤ ((-1 : ℝ)*pair X 2 2)+(4429330414947/1283150000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(8834226374657/2566300000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s1_0 : ((-697194291/2000000000 : ℝ)*X 0 0+(-4200521167/10000000000 : ℝ)*X 0 1+(-5279647233/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304070_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_1 : ((329856827/625000000 : ℝ)*X 1 0+(4203323377/10000000000 : ℝ)*X 1 1+(-3485208651/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304070_s1_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_2 : ((4060069283/10000000000 : ℝ)*X 2 0+(-4892296791/10000000000 : ℝ)*X 2 1+(4056474739/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304070_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_6 : ((290513757/625000000 : ℝ)*X 0 0+(-1850989833/5000000000 : ℝ)*X 0 1+(-2326514487/5000000000 : ℝ)*X 0 2+(290513757/625000000 : ℝ)*X 1 0+(-1850989833/5000000000 : ℝ)*X 1 1+(-2326514487/5000000000 : ℝ)*X 1 2+(290513757/625000000 : ℝ)*X 2 0+(-1850989833/5000000000 : ℝ)*X 2 1+(-2326514487/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304070_s1_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have hsep : (-38127/6250 : ℝ) < ((-18959/12500 : ℝ)*P 0+(-18959/12500 : ℝ)*P 1+(-18959/12500 : ℝ)*P 2+(1 : ℝ)*T) := by
    have hcertificate_margin : (-38127/6250 : ℝ) < (-112590869238512849798226183079080061/18736865539150000000000000000000000 : ℝ) := by norm_num
    linear_combination (1164717/500000000000 : ℝ)*(base1) + (321739/100000000000 : ℝ)*(base22) + (2008987/1000000000000 : ℝ)*(base25) + (516527291851/1000000000000 : ℝ)*(base39) + (82447203749/500000000000 : ℝ)*(base40) + (232576419927/1000000000000 : ℝ)*(base49) + (643003/1000000000000 : ℝ)*(base54) + (149964405209/500000000000 : ℝ)*(base59) + (18959/12500 : ℝ)*(major_s1_0) + (18959/12500 : ℝ)*(major_s1_1) + (1516719356997/1000000000000 : ℝ)*(major_s1_2) + (400604181249/200000000000 : ℝ)*(sp_s1_0) + (2003018576811/1000000000000 : ℝ)*(sp_s1_1) + (2003012707431/1000000000000 : ℝ)*(sp_s1_2) + (999997027563/1000000000000 : ℝ)*(sp_s1_6) + (2003018576811/1000000000000 : ℝ)*(f.sum) + (50871557403159831/131041693750000000000000000000 : ℝ)*base63 + (1009425944693019/2566300000000000000000000000 : ℝ)*base65 + (45494036868433/269610000000000000000000000 : ℝ)*base66 + (216547671854639/1283150000000000000000000000 : ℝ)*base69 + (29827433553121139207/45867479900000000000000000000000 : ℝ)*base71 + (19260700081021/178730000000000000000000000 : ℝ)*base72 + (28340677296377/89870000000000000000000000 : ℝ)*base75 + (22669127538633/178730000000000000000000000 : ℝ)*base76 + (48959290712146091/4818739530000000000000000000000 : ℝ)*base78 + hcertificate_margin
  linarith only [hsep,f.failure]

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem coarse_distinct_p004_b031 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ))
    (c : Fin 88) (hlo : 70 ≤ c.val) (hhi : c.val < 71)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by
  have hc : c=70 := by omega
  rcases hc with rfl
  · exact collision_c304070 p hpa (by linarith only [hpb]) X hX

end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ))
    (c : Fin 88) (hlo : 70 ≤ c.val) (hhi : c.val < 71)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p004_b031 p hpa hpb c hlo hhi hn63 hn87 X hX

#print axioms solution

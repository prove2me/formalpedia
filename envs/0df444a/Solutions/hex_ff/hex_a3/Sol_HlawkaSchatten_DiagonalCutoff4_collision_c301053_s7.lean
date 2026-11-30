-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c301053_s7
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T14:31:33.414176+00:00
-- url     : https://prove2.me/submissions/ff7fc77e-04c6-4715-b9c9-b50f5e9c7745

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
theorem collision_support_c301053_s7_s7_0 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-2619607327/10000000000 : ℝ)*x 0 + (5145756981/10000000000 : ℝ)*x 1 + (258417597/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2619607327/10000000000 : ℝ)^65 ≤ (3383003921323/20000000000000 : ℝ)^49 := by
    have hnat : (2619607327 : ℕ)^65*20000000000000^49 ≤ 3383003921323^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2619607327 10000000000 3383003921323 20000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5145756981/10000000000 : ℝ)^65 ≤ (10355441859501/25000000000000 : ℝ)^49 := by
    have hnat : (5145756981 : ℕ)^65*25000000000000^49 ≤ 10355441859501^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5145756981 10000000000 10355441859501 25000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (258417597/500000000 : ℝ)^65 ≤ (4166321293751/10000000000000 : ℝ)^49 := by
    have hnat : (258417597 : ℕ)^65*10000000000000^49 ≤ 4166321293751^49*500000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      258417597 500000000 4166321293751 10000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2619607327/10000000000 : ℝ), (5145756981/10000000000 : ℝ), (258417597/500000000 : ℝ)] ![(3383003921323/20000000000000 : ℝ), (10355441859501/25000000000000 : ℝ), (4166321293751/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2619607327/10000000000 : ℝ)|^65 ≤ (3383003921323/20000000000000 : ℝ)^49
        have hw : |(-2619607327/10000000000 : ℝ)|=(2619607327/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5145756981/10000000000 : ℝ)|^65 ≤ (10355441859501/25000000000000 : ℝ)^49
        have hw : |(5145756981/10000000000 : ℝ)|=(5145756981/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(258417597/500000000 : ℝ)|^65 ≤ (4166321293751/10000000000000 : ℝ)^49
        have hw : |(258417597/500000000 : ℝ)|=(258417597/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301053_s7_s7_1 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4559963583/10000000000 : ℝ)*x 0 + (-537581667/2500000000 : ℝ)*x 1 + (3040608253/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4559963583/10000000000 : ℝ)^65 ≤ (7057190140577/20000000000000 : ℝ)^49 := by
    have hnat : (4559963583 : ℕ)^65*20000000000000^49 ≤ 7057190140577^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4559963583 10000000000 7057190140577 20000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (537581667/2500000000 : ℝ)^65 ≤ (13018073146653/100000000000000 : ℝ)^49 := by
    have hnat : (537581667 : ℕ)^65*100000000000000^49 ≤ 13018073146653^49*2500000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      537581667 2500000000 13018073146653 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3040608253/5000000000 : ℝ)^65 ≤ (51695976125933/100000000000000 : ℝ)^49 := by
    have hnat : (3040608253 : ℕ)^65*100000000000000^49 ≤ 51695976125933^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3040608253 5000000000 51695976125933 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4559963583/10000000000 : ℝ), (-537581667/2500000000 : ℝ), (3040608253/5000000000 : ℝ)] ![(7057190140577/20000000000000 : ℝ), (13018073146653/100000000000000 : ℝ), (51695976125933/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4559963583/10000000000 : ℝ)|^65 ≤ (7057190140577/20000000000000 : ℝ)^49
        have hw : |(4559963583/10000000000 : ℝ)|=(4559963583/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-537581667/2500000000 : ℝ)|^65 ≤ (13018073146653/100000000000000 : ℝ)^49
        have hw : |(-537581667/2500000000 : ℝ)|=(537581667/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3040608253/5000000000 : ℝ)|^65 ≤ (51695976125933/100000000000000 : ℝ)^49
        have hw : |(3040608253/5000000000 : ℝ)|=(3040608253/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301053_s7_s7_2 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (915908123/2000000000 : ℝ)*x 0 + (607353869/1000000000 : ℝ)*x 1 + (-534012291/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (915908123/2000000000 : ℝ)^65 ≤ (1774352454563/5000000000000 : ℝ)^49 := by
    have hnat : (915908123 : ℕ)^65*5000000000000^49 ≤ 1774352454563^49*2000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      915908123 2000000000 1774352454563 5000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (607353869/1000000000 : ℝ)^65 ≤ (51609413246311/100000000000000 : ℝ)^49 := by
    have hnat : (607353869 : ℕ)^65*100000000000000^49 ≤ 51609413246311^49*1000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      607353869 1000000000 51609413246311 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (534012291/2500000000 : ℝ)^65 ≤ (12903537654839/100000000000000 : ℝ)^49 := by
    have hnat : (534012291 : ℕ)^65*100000000000000^49 ≤ 12903537654839^49*2500000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      534012291 2500000000 12903537654839 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(915908123/2000000000 : ℝ), (607353869/1000000000 : ℝ), (-534012291/2500000000 : ℝ)] ![(1774352454563/5000000000000 : ℝ), (51609413246311/100000000000000 : ℝ), (12903537654839/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(915908123/2000000000 : ℝ)|^65 ≤ (1774352454563/5000000000000 : ℝ)^49
        have hw : |(915908123/2000000000 : ℝ)|=(915908123/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(607353869/1000000000 : ℝ)|^65 ≤ (51609413246311/100000000000000 : ℝ)^49
        have hw : |(607353869/1000000000 : ℝ)|=(607353869/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-534012291/2500000000 : ℝ)|^65 ≤ (12903537654839/100000000000000 : ℝ)^49
        have hw : |(-534012291/2500000000 : ℝ)|=(534012291/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301053_s7_s7_6 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3206192469/5000000000 : ℝ)*x 0 + (1619362393/5000000000 : ℝ)*x 1 + (3207204879/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3206192469/5000000000 : ℝ)^65 ≤ (13865820733531/25000000000000 : ℝ)^49 := by
    have hnat : (3206192469 : ℕ)^65*25000000000000^49 ≤ 13865820733531^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3206192469 5000000000 13865820733531 25000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1619362393/5000000000 : ℝ)^65 ≤ (22412803424161/100000000000000 : ℝ)^49 := by
    have hnat : (1619362393 : ℕ)^65*100000000000000^49 ≤ 22412803424161^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1619362393 5000000000 22412803424161 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3207204879/10000000000 : ℝ)^65 ≤ (11061956810637/50000000000000 : ℝ)^49 := by
    have hnat : (3207204879 : ℕ)^65*50000000000000^49 ≤ 11061956810637^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3207204879 10000000000 11061956810637 50000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3206192469/5000000000 : ℝ), (1619362393/5000000000 : ℝ), (3207204879/10000000000 : ℝ)] ![(13865820733531/25000000000000 : ℝ), (22412803424161/100000000000000 : ℝ), (11061956810637/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3206192469/5000000000 : ℝ)|^65 ≤ (13865820733531/25000000000000 : ℝ)^49
        have hw : |(3206192469/5000000000 : ℝ)|=(3206192469/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1619362393/5000000000 : ℝ)|^65 ≤ (22412803424161/100000000000000 : ℝ)^49
        have hw : |(1619362393/5000000000 : ℝ)|=(1619362393/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3207204879/10000000000 : ℝ)|^65 ≤ (11061956810637/50000000000000 : ℝ)^49
        have hw : |(3207204879/10000000000 : ℝ)|=(3207204879/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301053_s7_s7_7 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-2518500077/10000000000 : ℝ)*x 0 + (4265090803/10000000000 : ℝ)*x 1 + (1519373161/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2518500077/10000000000 : ℝ)^65 ≤ (16054489069157/100000000000000 : ℝ)^49 := by
    have hnat : (2518500077 : ℕ)^65*100000000000000^49 ≤ 16054489069157^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2518500077 10000000000 16054489069157 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4265090803/10000000000 : ℝ)^65 ≤ (16145761808001/50000000000000 : ℝ)^49 := by
    have hnat : (4265090803 : ℕ)^65*50000000000000^49 ≤ 16145761808001^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4265090803 10000000000 16145761808001 50000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1519373161/2500000000 : ℝ)^65 ≤ (10330797460563/20000000000000 : ℝ)^49 := by
    have hnat : (1519373161 : ℕ)^65*20000000000000^49 ≤ 10330797460563^49*2500000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1519373161 2500000000 10330797460563 20000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2518500077/10000000000 : ℝ), (4265090803/10000000000 : ℝ), (1519373161/2500000000 : ℝ)] ![(16054489069157/100000000000000 : ℝ), (16145761808001/50000000000000 : ℝ), (10330797460563/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2518500077/10000000000 : ℝ)|^65 ≤ (16054489069157/100000000000000 : ℝ)^49
        have hw : |(-2518500077/10000000000 : ℝ)|=(2518500077/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4265090803/10000000000 : ℝ)|^65 ≤ (16145761808001/50000000000000 : ℝ)^49
        have hw : |(4265090803/10000000000 : ℝ)|=(4265090803/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1519373161/2500000000 : ℝ)|^65 ≤ (10330797460563/20000000000000 : ℝ)^49
        have hw : |(1519373161/2500000000 : ℝ)|=(1519373161/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301053_s7_s7_8 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2138711811/5000000000 : ℝ)*x 0 + (-1713166871/10000000000 : ℝ)*x 1 + (3314181593/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2138711811/5000000000 : ℝ)^65 ≤ (32415444566503/100000000000000 : ℝ)^49 := by
    have hnat : (2138711811 : ℕ)^65*100000000000000^49 ≤ 32415444566503^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2138711811 5000000000 32415444566503 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1713166871/10000000000 : ℝ)^65 ≤ (9629678853501/100000000000000 : ℝ)^49 := by
    have hnat : (1713166871 : ℕ)^65*100000000000000^49 ≤ 9629678853501^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1713166871 10000000000 9629678853501 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3314181593/5000000000 : ℝ)^65 ≤ (57954876573361/100000000000000 : ℝ)^49 := by
    have hnat : (3314181593 : ℕ)^65*100000000000000^49 ≤ 57954876573361^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3314181593 5000000000 57954876573361 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2138711811/5000000000 : ℝ), (-1713166871/10000000000 : ℝ), (3314181593/5000000000 : ℝ)] ![(32415444566503/100000000000000 : ℝ), (9629678853501/100000000000000 : ℝ), (57954876573361/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2138711811/5000000000 : ℝ)|^65 ≤ (32415444566503/100000000000000 : ℝ)^49
        have hw : |(2138711811/5000000000 : ℝ)|=(2138711811/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1713166871/10000000000 : ℝ)|^65 ≤ (9629678853501/100000000000000 : ℝ)^49
        have hw : |(-1713166871/10000000000 : ℝ)|=(1713166871/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3314181593/5000000000 : ℝ)|^65 ≤ (57954876573361/100000000000000 : ℝ)^49
        have hw : |(3314181593/5000000000 : ℝ)|=(3314181593/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301053_s7_s7_9 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4297121061/10000000000 : ℝ)*x 0 + (6880592113/10000000000 : ℝ)*x 1 + (-254416593/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4297121061/10000000000 : ℝ)^65 ≤ (1630680383999/5000000000000 : ℝ)^49 := by
    have hnat : (4297121061 : ℕ)^65*5000000000000^49 ≤ 1630680383999^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4297121061 10000000000 1630680383999 5000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6880592113/10000000000 : ℝ)^65 ≤ (60898370305869/100000000000000 : ℝ)^49 := by
    have hnat : (6880592113 : ℕ)^65*100000000000000^49 ≤ 60898370305869^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6880592113 10000000000 60898370305869 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (254416593/2000000000 : ℝ)^65 ≤ (6488022004957/100000000000000 : ℝ)^49 := by
    have hnat : (254416593 : ℕ)^65*100000000000000^49 ≤ 6488022004957^49*2000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      254416593 2000000000 6488022004957 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4297121061/10000000000 : ℝ), (6880592113/10000000000 : ℝ), (-254416593/2000000000 : ℝ)] ![(1630680383999/5000000000000 : ℝ), (60898370305869/100000000000000 : ℝ), (6488022004957/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4297121061/10000000000 : ℝ)|^65 ≤ (1630680383999/5000000000000 : ℝ)^49
        have hw : |(4297121061/10000000000 : ℝ)|=(4297121061/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(6880592113/10000000000 : ℝ)|^65 ≤ (60898370305869/100000000000000 : ℝ)^49
        have hw : |(6880592113/10000000000 : ℝ)|=(6880592113/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-254416593/2000000000 : ℝ)|^65 ≤ (6488022004957/100000000000000 : ℝ)^49
        have hw : |(-254416593/2000000000 : ℝ)|=(254416593/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301053_s7_s7_13 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (6182635313/10000000000 : ℝ)*x 0 + (2200501453/5000000000 : ℝ)*x 1 + (2209285021/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6182635313/10000000000 : ℝ)^65 ≤ (13210688015353/25000000000000 : ℝ)^49 := by
    have hnat : (6182635313 : ℕ)^65*25000000000000^49 ≤ 13210688015353^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6182635313 10000000000 13210688015353 25000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2200501453/5000000000 : ℝ)^65 ≤ (3366358460173/10000000000000 : ℝ)^49 := by
    have hnat : (2200501453 : ℕ)^65*10000000000000^49 ≤ 3366358460173^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2200501453 5000000000 3366358460173 10000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2209285021/10000000000 : ℝ)^65 ≤ (6746831659453/50000000000000 : ℝ)^49 := by
    have hnat : (2209285021 : ℕ)^65*50000000000000^49 ≤ 6746831659453^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2209285021 10000000000 6746831659453 50000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6182635313/10000000000 : ℝ), (2200501453/5000000000 : ℝ), (2209285021/10000000000 : ℝ)] ![(13210688015353/25000000000000 : ℝ), (3366358460173/10000000000000 : ℝ), (6746831659453/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6182635313/10000000000 : ℝ)|^65 ≤ (13210688015353/25000000000000 : ℝ)^49
        have hw : |(6182635313/10000000000 : ℝ)|=(6182635313/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2200501453/5000000000 : ℝ)|^65 ≤ (3366358460173/10000000000000 : ℝ)^49
        have hw : |(2200501453/5000000000 : ℝ)|=(2200501453/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2209285021/10000000000 : ℝ)|^65 ≤ (6746831659453/50000000000000 : ℝ)^49
        have hw : |(2209285021/10000000000 : ℝ)|=(2209285021/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301053_s7_s7_14 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-862396259/5000000000 : ℝ)*x 0 + (2483702217/5000000000 : ℝ)*x 1 + (1499404681/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (862396259/5000000000 : ℝ)^65 ≤ (1943292053223/20000000000000 : ℝ)^49 := by
    have hnat : (862396259 : ℕ)^65*20000000000000^49 ≤ 1943292053223^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      862396259 5000000000 1943292053223 20000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2483702217/5000000000 : ℝ)^65 ≤ (39528151641667/100000000000000 : ℝ)^49 := by
    have hnat : (2483702217 : ℕ)^65*100000000000000^49 ≤ 39528151641667^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2483702217 5000000000 39528151641667 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1499404681/2500000000 : ℝ)^65 ≤ (25377694042723/50000000000000 : ℝ)^49 := by
    have hnat : (1499404681 : ℕ)^65*50000000000000^49 ≤ 25377694042723^49*2500000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1499404681 2500000000 25377694042723 50000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-862396259/5000000000 : ℝ), (2483702217/5000000000 : ℝ), (1499404681/2500000000 : ℝ)] ![(1943292053223/20000000000000 : ℝ), (39528151641667/100000000000000 : ℝ), (25377694042723/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-862396259/5000000000 : ℝ)|^65 ≤ (1943292053223/20000000000000 : ℝ)^49
        have hw : |(-862396259/5000000000 : ℝ)|=(862396259/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2483702217/5000000000 : ℝ)|^65 ≤ (39528151641667/100000000000000 : ℝ)^49
        have hw : |(2483702217/5000000000 : ℝ)|=(2483702217/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1499404681/2500000000 : ℝ)|^65 ≤ (25377694042723/50000000000000 : ℝ)^49
        have hw : |(1499404681/2500000000 : ℝ)|=(1499404681/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301053_s7_s7_15 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2055120537/5000000000 : ℝ)*x 0 + (-936167527/5000000000 : ℝ)*x 1 + (6668446947/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2055120537/5000000000 : ℝ)^65 ≤ (6149122457299/20000000000000 : ℝ)^49 := by
    have hnat : (2055120537 : ℕ)^65*20000000000000^49 ≤ 6149122457299^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2055120537 5000000000 6149122457299 20000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (936167527/5000000000 : ℝ)^65 ≤ (10834142146617/100000000000000 : ℝ)^49 := by
    have hnat : (936167527 : ℕ)^65*100000000000000^49 ≤ 10834142146617^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      936167527 5000000000 10834142146617 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6668446947/10000000000 : ℝ)^65 ≤ (58420245545029/100000000000000 : ℝ)^49 := by
    have hnat : (6668446947 : ℕ)^65*100000000000000^49 ≤ 58420245545029^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6668446947 10000000000 58420245545029 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2055120537/5000000000 : ℝ), (-936167527/5000000000 : ℝ), (6668446947/10000000000 : ℝ)] ![(6149122457299/20000000000000 : ℝ), (10834142146617/100000000000000 : ℝ), (58420245545029/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2055120537/5000000000 : ℝ)|^65 ≤ (6149122457299/20000000000000 : ℝ)^49
        have hw : |(2055120537/5000000000 : ℝ)|=(2055120537/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-936167527/5000000000 : ℝ)|^65 ≤ (10834142146617/100000000000000 : ℝ)^49
        have hw : |(-936167527/5000000000 : ℝ)|=(936167527/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(6668446947/10000000000 : ℝ)|^65 ≤ (58420245545029/100000000000000 : ℝ)^49
        have hw : |(6668446947/10000000000 : ℝ)|=(6668446947/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301053_s7_s7_16 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5518879043/10000000000 : ℝ)*x 0 + (5706513859/10000000000 : ℝ)*x 1 + (-168994579/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5518879043/10000000000 : ℝ)^65 ≤ (45452448579703/100000000000000 : ℝ)^49 := by
    have hnat : (5518879043 : ℕ)^65*100000000000000^49 ≤ 45452448579703^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5518879043 10000000000 45452448579703 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5706513859/10000000000 : ℝ)^65 ≤ (47513662605459/100000000000000 : ℝ)^49 := by
    have hnat : (5706513859 : ℕ)^65*100000000000000^49 ≤ 47513662605459^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5706513859 10000000000 47513662605459 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (168994579/1250000000 : ℝ)^65 ≤ (7033888808007/100000000000000 : ℝ)^49 := by
    have hnat : (168994579 : ℕ)^65*100000000000000^49 ≤ 7033888808007^49*1250000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      168994579 1250000000 7033888808007 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5518879043/10000000000 : ℝ), (5706513859/10000000000 : ℝ), (-168994579/1250000000 : ℝ)] ![(45452448579703/100000000000000 : ℝ), (47513662605459/100000000000000 : ℝ), (7033888808007/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5518879043/10000000000 : ℝ)|^65 ≤ (45452448579703/100000000000000 : ℝ)^49
        have hw : |(5518879043/10000000000 : ℝ)|=(5518879043/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5706513859/10000000000 : ℝ)|^65 ≤ (47513662605459/100000000000000 : ℝ)^49
        have hw : |(5706513859/10000000000 : ℝ)|=(5706513859/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-168994579/1250000000 : ℝ)|^65 ≤ (7033888808007/100000000000000 : ℝ)^49
        have hw : |(-168994579/1250000000 : ℝ)|=(168994579/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301053_s7_s7_20 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1469677847/2000000000 : ℝ)*x 0 + (3048987/10000000 : ℝ)*x 1 + (2130783161/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1469677847/2000000000 : ℝ)^65 ≤ (33225367873267/50000000000000 : ℝ)^49 := by
    have hnat : (1469677847 : ℕ)^65*50000000000000^49 ≤ 33225367873267^49*2000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1469677847 2000000000 33225367873267 50000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3048987/10000000 : ℝ)^65 ≤ (10343953994449/50000000000000 : ℝ)^49 := by
    have hnat : (3048987 : ℕ)^65*50000000000000^49 ≤ 10343953994449^49*10000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3048987 10000000 10343953994449 50000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2130783161/10000000000 : ℝ)^65 ≤ (12861356254513/100000000000000 : ℝ)^49 := by
    have hnat : (2130783161 : ℕ)^65*100000000000000^49 ≤ 12861356254513^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2130783161 10000000000 12861356254513 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1469677847/2000000000 : ℝ), (3048987/10000000 : ℝ), (2130783161/10000000000 : ℝ)] ![(33225367873267/50000000000000 : ℝ), (10343953994449/50000000000000 : ℝ), (12861356254513/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1469677847/2000000000 : ℝ)|^65 ≤ (33225367873267/50000000000000 : ℝ)^49
        have hw : |(1469677847/2000000000 : ℝ)|=(1469677847/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3048987/10000000 : ℝ)|^65 ≤ (10343953994449/50000000000000 : ℝ)^49
        have hw : |(3048987/10000000 : ℝ)|=(3048987/10000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2130783161/10000000000 : ℝ)|^65 ≤ (12861356254513/100000000000000 : ℝ)^49
        have hw : |(2130783161/10000000000 : ℝ)|=(2130783161/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301053_s7_s7_21 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-414083409/2500000000 : ℝ)*x 0 + (558966641/1000000000 : ℝ)*x 1 + (5437392867/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (414083409/2500000000 : ℝ)^65 ≤ (1151027485827/12500000000000 : ℝ)^49 := by
    have hnat : (414083409 : ℕ)^65*12500000000000^49 ≤ 1151027485827^49*2500000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      414083409 2500000000 1151027485827 12500000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (558966641/1000000000 : ℝ)^65 ≤ (23113709701719/50000000000000 : ℝ)^49 := by
    have hnat : (558966641 : ℕ)^65*50000000000000^49 ≤ 23113709701719^49*1000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      558966641 1000000000 23113709701719 50000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5437392867/10000000000 : ℝ)^65 ≤ (44564360698063/100000000000000 : ℝ)^49 := by
    have hnat : (5437392867 : ℕ)^65*100000000000000^49 ≤ 44564360698063^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5437392867 10000000000 44564360698063 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-414083409/2500000000 : ℝ), (558966641/1000000000 : ℝ), (5437392867/10000000000 : ℝ)] ![(1151027485827/12500000000000 : ℝ), (23113709701719/50000000000000 : ℝ), (44564360698063/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-414083409/2500000000 : ℝ)|^65 ≤ (1151027485827/12500000000000 : ℝ)^49
        have hw : |(-414083409/2500000000 : ℝ)|=(414083409/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(558966641/1000000000 : ℝ)|^65 ≤ (23113709701719/50000000000000 : ℝ)^49
        have hw : |(558966641/1000000000 : ℝ)|=(558966641/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5437392867/10000000000 : ℝ)|^65 ≤ (44564360698063/100000000000000 : ℝ)^49
        have hw : |(5437392867/10000000000 : ℝ)|=(5437392867/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301053_s7_s7_22 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (173988763/312500000 : ℝ)*x 0 + (-1419602979/10000000000 : ℝ)*x 1 + (5615362681/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (173988763/312500000 : ℝ)^65 ≤ (9197187252653/20000000000000 : ℝ)^49 := by
    have hnat : (173988763 : ℕ)^65*20000000000000^49 ≤ 9197187252653^49*312500000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      173988763 312500000 9197187252653 20000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1419602979/10000000000 : ℝ)^65 ≤ (7504529021953/100000000000000 : ℝ)^49 := by
    have hnat : (1419602979 : ℕ)^65*100000000000000^49 ≤ 7504529021953^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1419602979 10000000000 7504529021953 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5615362681/10000000000 : ℝ)^65 ≤ (9301906940861/20000000000000 : ℝ)^49 := by
    have hnat : (5615362681 : ℕ)^65*20000000000000^49 ≤ 9301906940861^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5615362681 10000000000 9301906940861 20000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(173988763/312500000 : ℝ), (-1419602979/10000000000 : ℝ), (5615362681/10000000000 : ℝ)] ![(9197187252653/20000000000000 : ℝ), (7504529021953/100000000000000 : ℝ), (9301906940861/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(173988763/312500000 : ℝ)|^65 ≤ (9197187252653/20000000000000 : ℝ)^49
        have hw : |(173988763/312500000 : ℝ)|=(173988763/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1419602979/10000000000 : ℝ)|^65 ≤ (7504529021953/100000000000000 : ℝ)^49
        have hw : |(-1419602979/10000000000 : ℝ)|=(1419602979/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5615362681/10000000000 : ℝ)|^65 ≤ (9301906940861/20000000000000 : ℝ)^49
        have hw : |(5615362681/10000000000 : ℝ)|=(5615362681/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301053_s7_s7_23 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2042819151/5000000000 : ℝ)*x 0 + (1357478329/2000000000 : ℝ)*x 1 + (-1721481557/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2042819151/5000000000 : ℝ)^65 ≤ (1906357713901/6250000000000 : ℝ)^49 := by
    have hnat : (2042819151 : ℕ)^65*6250000000000^49 ≤ 1906357713901^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2042819151 5000000000 1906357713901 6250000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1357478329/2000000000 : ℝ)^65 ≤ (29903275487503/50000000000000 : ℝ)^49 := by
    have hnat : (1357478329 : ℕ)^65*50000000000000^49 ≤ 29903275487503^49*2000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1357478329 2000000000 29903275487503 50000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1721481557/10000000000 : ℝ)^65 ≤ (1938345116387/20000000000000 : ℝ)^49 := by
    have hnat : (1721481557 : ℕ)^65*20000000000000^49 ≤ 1938345116387^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1721481557 10000000000 1938345116387 20000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2042819151/5000000000 : ℝ), (1357478329/2000000000 : ℝ), (-1721481557/10000000000 : ℝ)] ![(1906357713901/6250000000000 : ℝ), (29903275487503/50000000000000 : ℝ), (1938345116387/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2042819151/5000000000 : ℝ)|^65 ≤ (1906357713901/6250000000000 : ℝ)^49
        have hw : |(2042819151/5000000000 : ℝ)|=(2042819151/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1357478329/2000000000 : ℝ)|^65 ≤ (29903275487503/50000000000000 : ℝ)^49
        have hw : |(1357478329/2000000000 : ℝ)|=(1357478329/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1721481557/10000000000 : ℝ)|^65 ≤ (1938345116387/20000000000000 : ℝ)^49
        have hw : |(-1721481557/10000000000 : ℝ)|=(1721481557/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c301053_s7_s7_27 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1858787579/2500000000 : ℝ)*x 0 + (1282157439/5000000000 : ℝ)*x 1 + (2519560169/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1858787579/2500000000 : ℝ)^65 ≤ (67493494941097/100000000000000 : ℝ)^49 := by
    have hnat : (1858787579 : ℕ)^65*100000000000000^49 ≤ 67493494941097^49*2500000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1858787579 2500000000 67493494941097 100000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1282157439/5000000000 : ℝ)^65 ≤ (328861021563/2000000000000 : ℝ)^49 := by
    have hnat : (1282157439 : ℕ)^65*2000000000000^49 ≤ 328861021563^49*5000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1282157439 5000000000 328861021563 2000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2519560169/10000000000 : ℝ)^65 ≤ (8031726981959/50000000000000 : ℝ)^49 := by
    have hnat : (2519560169 : ℕ)^65*50000000000000^49 ≤ 8031726981959^49*10000000000^65 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2519560169 10000000000 8031726981959 50000000000000 65 49 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (65/16 : ℝ)) 65 49 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1858787579/2500000000 : ℝ), (1282157439/5000000000 : ℝ), (2519560169/10000000000 : ℝ)] ![(67493494941097/100000000000000 : ℝ), (328861021563/2000000000000 : ℝ), (8031726981959/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1858787579/2500000000 : ℝ)|^65 ≤ (67493494941097/100000000000000 : ℝ)^49
        have hw : |(1858787579/2500000000 : ℝ)|=(1858787579/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1282157439/5000000000 : ℝ)|^65 ≤ (328861021563/2000000000000 : ℝ)^49
        have hw : |(1282157439/5000000000 : ℝ)|=(1282157439/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2519560169/10000000000 : ℝ)|^65 ≤ (8031726981959/50000000000000 : ℝ)^49
        have hw : |(2519560169/10000000000 : ℝ)|=(2519560169/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c301053_s7 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]])
    (hprev6 : (0 : ℝ) ≤ ((49051/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(49051/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(28519/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(28519/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(55833/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(55833/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((31407/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(31407/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(7221/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(7221/20000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(8701/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(8701/25000 : ℝ)*X 1 2) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (4759/6250 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (4759/6250 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (4759/6250 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (4759/6250 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((-1 : ℝ)*(X 0 2+X 2 2)) ∧ ((-1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((-1 : ℝ)*pair X 1 2) ∧ ((-1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (4759/6250 : ℝ)*P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (4759/6250 : ℝ)*P 2 ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((-1 : ℝ)*(X 0 1+X 1 1)) ∧ ((-1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((-1 : ℝ)*pair X 2 1) ∧ ((-1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base49 : ((1 : ℝ)*X 0 2+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.1]
  have base59 : ((1 : ℝ)*X 0 1+(1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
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
  rcases hprev6 with ⟨ratio_s6_0,ratio_s6_1,ratio_s6_2⟩
  have s7_pow0 : (49051/100000 : ℝ) ^ (129/32 : ℝ) ≤ (2830702399970448437/50000000000000000000 : ℝ) := by
    have hpowers : (49051/100000 : ℝ)^129 ≤ (2830702399970448437/50000000000000000000 : ℝ)^32 := by
      have hnat : (49051 : ℕ)^129*50000000000000000000^32 ≤ 2830702399970448437^32*100000^129 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        49051 100000 2830702399970448437 50000000000000000000 129 32 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (49051/100000 : ℝ)) (X := (2830702399970448437/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have s7_corner0a : (52830702399970448437/50000000000000000000 : ℝ) ≤ (2027508768950183/2000000000000000 : ℝ) ^ (129/32 : ℝ) := by
    have hpowers : (52830702399970448437/50000000000000000000 : ℝ)^32 ≤ (2027508768950183/2000000000000000 : ℝ)^129 := by
      have hnat : (52830702399970448437 : ℕ)^32*2000000000000000^129 ≤ 2027508768950183^129*50000000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        52830702399970448437 50000000000000000000 2027508768950183 2000000000000000 32 129 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2027508768950183/2000000000000000 : ℝ)) (X := (52830702399970448437/50000000000000000000 : ℝ)) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have s7_corner0b : (27830702399970448437/25000000000000000000 : ℝ) ≤ (10269652781591173/10000000000000000 : ℝ) ^ (129/32 : ℝ) := by
    have hpowers : (27830702399970448437/25000000000000000000 : ℝ)^32 ≤ (10269652781591173/10000000000000000 : ℝ)^129 := by
      have hnat : (27830702399970448437 : ℕ)^32*10000000000000000^129 ≤ 10269652781591173^129*25000000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        27830702399970448437 25000000000000000000 10269652781591173 10000000000000000 32 129 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10269652781591173/10000000000000000 : ℝ)) (X := (27830702399970448437/25000000000000000000 : ℝ)) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have major_s7_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(27508768950183/981020000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(66054468420129/2452550000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (129/32 : ℝ)) (rho := (49051/100000 : ℝ)) (alpha := (27508768950183/981020000000000 : ℝ)) (beta := (66054468420129/2452550000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s7_pow0,s7_corner0a]) (by linarith only [s7_pow0,s7_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (49051/100000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s6_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(27508768950183/981020000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(66054468420129/2452550000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s7_pow1 : (28519/50000 : ℝ) ^ (129/32 : ℝ) ≤ (520004729732946791/5000000000000000000 : ℝ) := by
    have hpowers : (28519/50000 : ℝ)^129 ≤ (520004729732946791/5000000000000000000 : ℝ)^32 := by
      have hnat : (28519 : ℕ)^129*5000000000000000000^32 ≤ 520004729732946791^32*50000^129 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        28519 50000 520004729732946791 5000000000000000000 129 32 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (28519/50000 : ℝ)) (X := (520004729732946791/5000000000000000000 : ℝ)) (by norm_num) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have s7_corner1a : (5520004729732946791/5000000000000000000 : ℝ) ≤ (5124235626545181/5000000000000000 : ℝ) ^ (129/32 : ℝ) := by
    have hpowers : (5520004729732946791/5000000000000000000 : ℝ)^32 ≤ (5124235626545181/5000000000000000 : ℝ)^129 := by
      have hnat : (5520004729732946791 : ℕ)^32*5000000000000000^129 ≤ 5124235626545181^129*5000000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5520004729732946791 5000000000000000000 5124235626545181 5000000000000000 32 129 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5124235626545181/5000000000000000 : ℝ)) (X := (5520004729732946791/5000000000000000000 : ℝ)) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have s7_corner1b : (3020004729732946791/2500000000000000000 : ℝ) ≤ (209598347123321/200000000000000 : ℝ) ^ (129/32 : ℝ) := by
    have hpowers : (3020004729732946791/2500000000000000000 : ℝ)^32 ≤ (209598347123321/200000000000000 : ℝ)^129 := by
      have hnat : (3020004729732946791 : ℕ)^32*200000000000000^129 ≤ 209598347123321^129*2500000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3020004729732946791 2500000000000000000 209598347123321 200000000000000 32 129 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (209598347123321/200000000000000 : ℝ)) (X := (3020004729732946791/2500000000000000000 : ℝ)) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have major_s7_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(124235626545181/2851900000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(28930762884461/712975000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (129/32 : ℝ)) (rho := (28519/50000 : ℝ)) (alpha := (124235626545181/2851900000000000 : ℝ)) (beta := (28930762884461/712975000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s7_pow1,s7_corner1a]) (by linarith only [s7_pow1,s7_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (28519/50000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s6_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(124235626545181/2851900000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(28930762884461/712975000000000 : ℝ)*((-1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s7_pow2 : (55833/100000 : ℝ) ^ (129/32 : ℝ) ≤ (9542324867575299161/100000000000000000000 : ℝ) := by
    have hpowers : (55833/100000 : ℝ)^129 ≤ (9542324867575299161/100000000000000000000 : ℝ)^32 := by
      have hnat : (55833 : ℕ)^129*100000000000000000000^32 ≤ 9542324867575299161^32*100000^129 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        55833 100000 9542324867575299161 100000000000000000000 129 32 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (55833/100000 : ℝ)) (X := (9542324867575299161/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have s7_corner2a : (109542324867575299161/100000000000000000000 : ℝ) ≤ (10228660855894409/10000000000000000 : ℝ) ^ (129/32 : ℝ) := by
    have hpowers : (109542324867575299161/100000000000000000000 : ℝ)^32 ≤ (10228660855894409/10000000000000000 : ℝ)^129 := by
      have hnat : (109542324867575299161 : ℕ)^32*10000000000000000^129 ≤ 10228660855894409^129*100000000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        109542324867575299161 100000000000000000000 10228660855894409 10000000000000000 32 129 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10228660855894409/10000000000000000 : ℝ)) (X := (109542324867575299161/100000000000000000000 : ℝ)) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have s7_corner2b : (59542324867575299161/50000000000000000000 : ℝ) ≤ (326337483523279/312500000000000 : ℝ) ^ (129/32 : ℝ) := by
    have hpowers : (59542324867575299161/50000000000000000000 : ℝ)^32 ≤ (326337483523279/312500000000000 : ℝ)^129 := by
      have hnat : (59542324867575299161 : ℕ)^32*312500000000000^129 ≤ 326337483523279^129*50000000000000000000^32 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        59542324867575299161 50000000000000000000 326337483523279 312500000000000 32 129 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (326337483523279/312500000000000 : ℝ)) (X := (59542324867575299161/50000000000000000000 : ℝ)) (by norm_num) 129 32 (by norm_num) hpowers
    exact h
  have major_s7_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(228660855894409/5583300000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(71379538950173/1861100000000000 : ℝ)*((-1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (129/32 : ℝ)) (rho := (55833/100000 : ℝ)) (alpha := (228660855894409/5583300000000000 : ℝ)) (beta := (71379538950173/1861100000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s7_pow2,s7_corner2a]) (by linarith only [s7_pow2,s7_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (55833/100000 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s6_2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(228660855894409/5583300000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(71379538950173/1861100000000000 : ℝ)*((-1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s7_0 : ((-2619607327/10000000000 : ℝ)*X 0 0+(5145756981/10000000000 : ℝ)*X 0 1+(258417597/500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c301053_s7_s7_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_1 : ((4559963583/10000000000 : ℝ)*X 1 0+(-537581667/2500000000 : ℝ)*X 1 1+(3040608253/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c301053_s7_s7_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_2 : ((915908123/2000000000 : ℝ)*X 2 0+(607353869/1000000000 : ℝ)*X 2 1+(-534012291/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c301053_s7_s7_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_6 : ((3206192469/5000000000 : ℝ)*X 0 0+(1619362393/5000000000 : ℝ)*X 0 1+(3207204879/10000000000 : ℝ)*X 0 2+(3206192469/5000000000 : ℝ)*X 1 0+(1619362393/5000000000 : ℝ)*X 1 1+(3207204879/10000000000 : ℝ)*X 1 2+(3206192469/5000000000 : ℝ)*X 2 0+(1619362393/5000000000 : ℝ)*X 2 1+(3207204879/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c301053_s7_s7_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_7 : ((-2518500077/10000000000 : ℝ)*X 0 0+(4265090803/10000000000 : ℝ)*X 0 1+(1519373161/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c301053_s7_s7_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_8 : ((2138711811/5000000000 : ℝ)*X 1 0+(-1713166871/10000000000 : ℝ)*X 1 1+(3314181593/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c301053_s7_s7_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_9 : ((4297121061/10000000000 : ℝ)*X 2 0+(6880592113/10000000000 : ℝ)*X 2 1+(-254416593/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c301053_s7_s7_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_13 : ((6182635313/10000000000 : ℝ)*X 0 0+(2200501453/5000000000 : ℝ)*X 0 1+(2209285021/10000000000 : ℝ)*X 0 2+(6182635313/10000000000 : ℝ)*X 1 0+(2200501453/5000000000 : ℝ)*X 1 1+(2209285021/10000000000 : ℝ)*X 1 2+(6182635313/10000000000 : ℝ)*X 2 0+(2200501453/5000000000 : ℝ)*X 2 1+(2209285021/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c301053_s7_s7_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_14 : ((-862396259/5000000000 : ℝ)*X 0 0+(2483702217/5000000000 : ℝ)*X 0 1+(1499404681/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c301053_s7_s7_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_15 : ((2055120537/5000000000 : ℝ)*X 1 0+(-936167527/5000000000 : ℝ)*X 1 1+(6668446947/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c301053_s7_s7_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_16 : ((5518879043/10000000000 : ℝ)*X 2 0+(5706513859/10000000000 : ℝ)*X 2 1+(-168994579/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c301053_s7_s7_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_20 : ((1469677847/2000000000 : ℝ)*X 0 0+(3048987/10000000 : ℝ)*X 0 1+(2130783161/10000000000 : ℝ)*X 0 2+(1469677847/2000000000 : ℝ)*X 1 0+(3048987/10000000 : ℝ)*X 1 1+(2130783161/10000000000 : ℝ)*X 1 2+(1469677847/2000000000 : ℝ)*X 2 0+(3048987/10000000 : ℝ)*X 2 1+(2130783161/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c301053_s7_s7_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_21 : ((-414083409/2500000000 : ℝ)*X 0 0+(558966641/1000000000 : ℝ)*X 0 1+(5437392867/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c301053_s7_s7_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_22 : ((173988763/312500000 : ℝ)*X 1 0+(-1419602979/10000000000 : ℝ)*X 1 1+(5615362681/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c301053_s7_s7_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_23 : ((2042819151/5000000000 : ℝ)*X 2 0+(1357478329/2000000000 : ℝ)*X 2 1+(-1721481557/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c301053_s7_s7_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_27 : ((1858787579/2500000000 : ℝ)*X 0 0+(1282157439/5000000000 : ℝ)*X 0 1+(2519560169/10000000000 : ℝ)*X 0 2+(1858787579/2500000000 : ℝ)*X 1 0+(1282157439/5000000000 : ℝ)*X 1 1+(2519560169/10000000000 : ℝ)*X 1 2+(1858787579/2500000000 : ℝ)*X 2 0+(1282157439/5000000000 : ℝ)*X 2 1+(2519560169/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c301053_s7_s7_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s7_0 : (0 : ℝ) ≤ ((31407/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(31407/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (219451020263210852717696733/17486068362500000000000000000000 : ℝ) := by norm_num
    linear_combination (30060811147/1000000000000 : ℝ)*(base49) + (55106842431/100000000000 : ℝ)*(base59) + (692711753089/125000000000 : ℝ)*(major_s7_0) + (692711753089/125000000000 : ℝ)*(major_s7_1) + (692711753089/125000000000 : ℝ)*(major_s7_2) + (25644883/500000000000 : ℝ)*(sp_s7_0) + (957361/40000000000 : ℝ)*(sp_s7_6) + (7337017935659/1000000000000 : ℝ)*(sp_s7_7) + (7336827768797/1000000000000 : ℝ)*(sp_s7_8) + (7336901034323/1000000000000 : ℝ)*(sp_s7_9) + (3746287702161/1000000000000 : ℝ)*(sp_s7_13) + (3004459/1000000000000 : ℝ)*(sp_s7_14) + (244461087/1000000000000 : ℝ)*(sp_s7_15) + (4279889/25000000000 : ℝ)*(sp_s7_23) + (1873155818093/500000000000 : ℝ)*(f.failure) + (1834268057471/250000000000 : ℝ)*(f.sum) + (461977557219016097/2487970823437500000000000000000 : ℝ)*base63 + (178512686666563/930550000000000000000000000 : ℝ)*base64 + (122475748966431/356487500000000000000000000 : ℝ)*base66 + (360157120474871/2791650000000000000000000000 : ℝ)*base68 + (5478524369119175197/45644408050000000000000000000000 : ℝ)*base71 + (756176664318837/2452550000000000000000000000 : ℝ)*base72 + (212196738149083/712975000000000000000000000 : ℝ)*base75 + (219128706301183/490510000000000000000000000 : ℝ)*base77 + (6921204656635860197/69944273450000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base84 + (2767/12500000000000000 : ℝ)*base86 + (2767/12500000000000000 : ℝ)*base88 + (2767/12500000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s7_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(7221/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(7221/20000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (6678547928765785069612487799093/650866436588975000000000000000000000 : ℝ) := by norm_num
    linear_combination (608969/1000000000000 : ℝ)*(base39) + (57928708131/500000000000 : ℝ)*(base49) + (171093935383/1000000000000 : ℝ)*(base59) + (2718988349529/500000000000 : ℝ)*(major_s7_0) + (2718988349529/500000000000 : ℝ)*(major_s7_1) + (2718988349529/500000000000 : ℝ)*(major_s7_2) + (6728913/500000000000 : ℝ)*(sp_s7_1) + (10110177/500000000000 : ℝ)*(sp_s7_2) + (54430883/1000000000000 : ℝ)*(sp_s7_7) + (449981199371/62500000000 : ℝ)*(sp_s7_14) + (7199740162993/1000000000000 : ℝ)*(sp_s7_15) + (1439946680093/200000000000 : ℝ)*(sp_s7_16) + (367609975889/100000000000 : ℝ)*(sp_s7_20) + (96598063/1000000000000 : ℝ)*(sp_s7_27) + (459524544619/125000000000 : ℝ)*(f.failure) + (7199753620819/1000000000000 : ℝ)*(f.sum) + (11372800652385978263/26538355450000000000000000000000 : ℝ)*base62 + (337011505610901/465275000000000000000000000 : ℝ)*base64 + (472523961702011/1425950000000000000000000000 : ℝ)*base66 + (703070394651603/930550000000000000000000000 : ℝ)*base68 + (9006810930616010401/22822204025000000000000000000000 : ℝ)*base70 + (1122270141884419/1226275000000000000000000000 : ℝ)*base72 + (270884636633809/356487500000000000000000000 : ℝ)*base74 + (61733067219913/122627500000000000000000000 : ℝ)*base76 + (30397049965090302463/69944273450000000000000000000000 : ℝ)*base78 + (1011/3125000000000000 : ℝ)*base86 + (1011/3125000000000000 : ℝ)*base88 + (1011/3125000000000000 : ℝ)*base90 + (1/1000000000000 : ℝ)*base93 + hcertificate_margin
  have ratio_s7_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(8701/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(8701/25000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (16885079039737898043780251549281/1301732873177950000000000000000000000 : ℝ) := by norm_num
    linear_combination (55261596037/250000000000 : ℝ)*(base40) + (205597/40000000000 : ℝ)*(base49) + (121296040991/500000000000 : ℝ)*(base59) + (5029657808977/1000000000000 : ℝ)*(major_s7_0) + (5029657808977/1000000000000 : ℝ)*(major_s7_1) + (5029657808977/1000000000000 : ℝ)*(major_s7_2) + (28047161/1000000000000 : ℝ)*(sp_s7_0) + (70000563/1000000000000 : ℝ)*(sp_s7_2) + (2124059/50000000000 : ℝ)*(sp_s7_9) + (246647393/1000000000000 : ℝ)*(sp_s7_20) + (6659119778653/1000000000000 : ℝ)*(sp_s7_21) + (3329573912907/500000000000 : ℝ)*(sp_s7_22) + (832379418009/125000000000 : ℝ)*(sp_s7_23) + (679983364199/200000000000 : ℝ)*(sp_s7_27) + (3400163468387/1000000000000 : ℝ)*(f.failure) + (3329573912907/500000000000 : ℝ)*(f.sum) + (20065410775347529853/39807533175000000000000000000000 : ℝ)*base62 + (1051844744309931/1861100000000000000000000000 : ℝ)*base64 + (48192824422599/1425950000000000000000000000 : ℝ)*base66 + (4076777589474077/5583300000000000000000000000 : ℝ)*base68 + (32025928764849355003/45644408050000000000000000000000 : ℝ)*base70 + (147101278906277/2452550000000000000000000000 : ℝ)*base72 + (3353330742271523/2851900000000000000000000000 : ℝ)*base74 + (1437266462870929/981020000000000000000000000 : ℝ)*base76 + (49598563754777204893/69944273450000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base85 + (5353/25000000000000000 : ℝ)*base86 + (5353/25000000000000000 : ℝ)*base88 + (5353/25000000000000000 : ℝ)*base90 + (1/1000000000000 : ℝ)*base93 + hcertificate_margin
  exact ⟨ratio_s7_0,ratio_s7_1,ratio_s7_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]])
    (hprev6 : (0 : ℝ) ≤ ((49051/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(49051/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(28519/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(28519/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(55833/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(55833/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((31407/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(31407/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(7221/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(7221/20000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(8701/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(8701/25000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c301053_s7 p hpa hpb X hX hprev6

#print axioms solution

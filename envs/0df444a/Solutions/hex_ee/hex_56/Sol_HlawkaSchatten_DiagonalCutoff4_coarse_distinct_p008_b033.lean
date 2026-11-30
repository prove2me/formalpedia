-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p008_b033
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T21:27:01.523476+00:00
-- url     : https://prove2.me/submissions/e533d015-0b42-4319-b391-9f331a9d4c7e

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
theorem collision_support_c308070_s0_0 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-417593577/2000000000 : ℝ)*x 0 + (-2157171633/5000000000 : ℝ)*x 1 + (-6186322063/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (417593577/2000000000 : ℝ)^69 ≤ (3253100104089/25000000000000 : ℝ)^53 := by
    have hnat : (417593577 : ℕ)^69*25000000000000^53 ≤ 3253100104089^53*2000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      417593577 2000000000 3253100104089 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2157171633/5000000000 : ℝ)^69 ≤ (8368358434527/25000000000000 : ℝ)^53 := by
    have hnat : (2157171633 : ℕ)^69*25000000000000^53 ≤ 8368358434527^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2157171633 5000000000 8368358434527 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6186322063/10000000000 : ℝ)^69 ≤ (10702833164871/20000000000000 : ℝ)^53 := by
    have hnat : (6186322063 : ℕ)^69*20000000000000^53 ≤ 10702833164871^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6186322063 10000000000 10702833164871 20000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-417593577/2000000000 : ℝ), (-2157171633/5000000000 : ℝ), (-6186322063/10000000000 : ℝ)] ![(3253100104089/25000000000000 : ℝ), (8368358434527/25000000000000 : ℝ), (10702833164871/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-417593577/2000000000 : ℝ)|^69 ≤ (3253100104089/25000000000000 : ℝ)^53
        have hw : |(-417593577/2000000000 : ℝ)|=(417593577/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2157171633/5000000000 : ℝ)|^69 ≤ (8368358434527/25000000000000 : ℝ)^53
        have hw : |(-2157171633/5000000000 : ℝ)|=(2157171633/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-6186322063/10000000000 : ℝ)|^69 ≤ (10702833164871/20000000000000 : ℝ)^53
        have hw : |(-6186322063/10000000000 : ℝ)|=(6186322063/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308070_s0_1 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (773290247/1250000000 : ℝ)*x 0 + (2157171651/5000000000 : ℝ)*x 1 + (-2087967961/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (773290247/1250000000 : ℝ)^69 ≤ (2140566593783/4000000000000 : ℝ)^53 := by
    have hnat : (773290247 : ℕ)^69*4000000000000^53 ≤ 2140566593783^53*1250000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      773290247 1250000000 2140566593783 4000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2157171651/5000000000 : ℝ)^69 ≤ (1673671705087/5000000000000 : ℝ)^53 := by
    have hnat : (2157171651 : ℕ)^69*5000000000000^53 ≤ 1673671705087^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2157171651 5000000000 1673671705087 5000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2087967961/10000000000 : ℝ)^69 ≤ (650620051649/5000000000000 : ℝ)^53 := by
    have hnat : (2087967961 : ℕ)^69*5000000000000^53 ≤ 650620051649^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2087967961 10000000000 650620051649 5000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(773290247/1250000000 : ℝ), (2157171651/5000000000 : ℝ), (-2087967961/10000000000 : ℝ)] ![(2140566593783/4000000000000 : ℝ), (1673671705087/5000000000000 : ℝ), (650620051649/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(773290247/1250000000 : ℝ)|^69 ≤ (2140566593783/4000000000000 : ℝ)^53
        have hw : |(773290247/1250000000 : ℝ)|=(773290247/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2157171651/5000000000 : ℝ)|^69 ≤ (1673671705087/5000000000000 : ℝ)^53
        have hw : |(2157171651/5000000000 : ℝ)|=(2157171651/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2087967961/10000000000 : ℝ)|^69 ≤ (650620051649/5000000000000 : ℝ)^53
        have hw : |(-2087967961/10000000000 : ℝ)|=(2087967961/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308070_s0_6 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5221507429/10000000000 : ℝ)*x 0 + (-278673563/1250000000 : ℝ)*x 1 + (-2610753773/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5221507429/10000000000 : ℝ)^69 ≤ (4291431747603/10000000000000 : ℝ)^53 := by
    have hnat : (5221507429 : ℕ)^69*10000000000000^53 ≤ 4291431747603^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5221507429 10000000000 4291431747603 10000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (278673563/1250000000 : ℝ)^69 ≤ (14171363772849/100000000000000 : ℝ)^53 := by
    have hnat : (278673563 : ℕ)^69*100000000000000^53 ≤ 14171363772849^53*1250000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      278673563 1250000000 14171363772849 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2610753773/5000000000 : ℝ)^69 ≤ (42914318727917/100000000000000 : ℝ)^53 := by
    have hnat : (2610753773 : ℕ)^69*100000000000000^53 ≤ 42914318727917^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2610753773 5000000000 42914318727917 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5221507429/10000000000 : ℝ), (-278673563/1250000000 : ℝ), (-2610753773/5000000000 : ℝ)] ![(4291431747603/10000000000000 : ℝ), (14171363772849/100000000000000 : ℝ), (42914318727917/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5221507429/10000000000 : ℝ)|^69 ≤ (4291431747603/10000000000000 : ℝ)^53
        have hw : |(5221507429/10000000000 : ℝ)|=(5221507429/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-278673563/1250000000 : ℝ)|^69 ≤ (14171363772849/100000000000000 : ℝ)^53
        have hw : |(-278673563/1250000000 : ℝ)|=(278673563/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2610753773/5000000000 : ℝ)|^69 ≤ (42914318727917/100000000000000 : ℝ)^53
        have hw : |(-2610753773/5000000000 : ℝ)|=(2610753773/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308070_s0_7 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-1933046347/10000000000 : ℝ)*x 0 + (-945659781/2000000000 : ℝ)*x 1 + (-1183669611/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1933046347/10000000000 : ℝ)^69 ≤ (235395539891/2000000000000 : ℝ)^53 := by
    have hnat : (1933046347 : ℕ)^69*2000000000000^53 ≤ 235395539891^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1933046347 10000000000 235395539891 2000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (945659781/2000000000 : ℝ)^69 ≤ (18857001697901/50000000000000 : ℝ)^53 := by
    have hnat : (945659781 : ℕ)^69*50000000000000^53 ≤ 18857001697901^53*2000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      945659781 2000000000 18857001697901 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1183669611/2000000000 : ℝ)^69 ≤ (12629054899691/25000000000000 : ℝ)^53 := by
    have hnat : (1183669611 : ℕ)^69*25000000000000^53 ≤ 12629054899691^53*2000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1183669611 2000000000 12629054899691 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1933046347/10000000000 : ℝ), (-945659781/2000000000 : ℝ), (-1183669611/2000000000 : ℝ)] ![(235395539891/2000000000000 : ℝ), (18857001697901/50000000000000 : ℝ), (12629054899691/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1933046347/10000000000 : ℝ)|^69 ≤ (235395539891/2000000000000 : ℝ)^53
        have hw : |(-1933046347/10000000000 : ℝ)|=(1933046347/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-945659781/2000000000 : ℝ)|^69 ≤ (18857001697901/50000000000000 : ℝ)^53
        have hw : |(-945659781/2000000000 : ℝ)|=(945659781/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1183669611/2000000000 : ℝ)|^69 ≤ (12629054899691/25000000000000 : ℝ)^53
        have hw : |(-1183669611/2000000000 : ℝ)|=(1183669611/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308070_s0_8 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (6156483613/10000000000 : ℝ)*x 0 + (2349818083/5000000000 : ℝ)*x 1 + (-813560919/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6156483613/10000000000 : ℝ)^69 ≤ (3323648426223/6250000000000 : ℝ)^53 := by
    have hnat : (6156483613 : ℕ)^69*6250000000000^53 ≤ 3323648426223^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6156483613 10000000000 3323648426223 6250000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2349818083/5000000000 : ℝ)^69 ≤ (37416637955451/100000000000000 : ℝ)^53 := by
    have hnat : (2349818083 : ℕ)^69*100000000000000^53 ≤ 37416637955451^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2349818083 5000000000 37416637955451 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (813560919/5000000000 : ℝ)^69 ≤ (4702493606309/50000000000000 : ℝ)^53 := by
    have hnat : (813560919 : ℕ)^69*50000000000000^53 ≤ 4702493606309^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      813560919 5000000000 4702493606309 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6156483613/10000000000 : ℝ), (2349818083/5000000000 : ℝ), (-813560919/5000000000 : ℝ)] ![(3323648426223/6250000000000 : ℝ), (37416637955451/100000000000000 : ℝ), (4702493606309/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6156483613/10000000000 : ℝ)|^69 ≤ (3323648426223/6250000000000 : ℝ)^53
        have hw : |(6156483613/10000000000 : ℝ)|=(6156483613/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2349818083/5000000000 : ℝ)|^69 ≤ (37416637955451/100000000000000 : ℝ)^53
        have hw : |(2349818083/5000000000 : ℝ)|=(2349818083/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-813560919/5000000000 : ℝ)|^69 ≤ (4702493606309/50000000000000 : ℝ)^53
        have hw : |(-813560919/5000000000 : ℝ)|=(813560919/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308070_s0_9 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (7793933/19531250 : ℝ)*x 0 + (-4490852771/10000000000 : ℝ)*x 1 + (2207452827/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (7793933/19531250 : ℝ)^69 ≤ (1209600142079/4000000000000 : ℝ)^53 := by
    have hnat : (7793933 : ℕ)^69*4000000000000^53 ≤ 1209600142079^53*19531250^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7793933 19531250 1209600142079 4000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4490852771/10000000000 : ℝ)^69 ≤ (7053448094863/20000000000000 : ℝ)^53 := by
    have hnat : (4490852771 : ℕ)^69*20000000000000^53 ≤ 7053448094863^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4490852771 10000000000 7053448094863 20000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2207452827/5000000000 : ℝ)^69 ≤ (8623188990729/25000000000000 : ℝ)^53 := by
    have hnat : (2207452827 : ℕ)^69*25000000000000^53 ≤ 8623188990729^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2207452827 5000000000 8623188990729 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(7793933/19531250 : ℝ), (-4490852771/10000000000 : ℝ), (2207452827/5000000000 : ℝ)] ![(1209600142079/4000000000000 : ℝ), (7053448094863/20000000000000 : ℝ), (8623188990729/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(7793933/19531250 : ℝ)|^69 ≤ (1209600142079/4000000000000 : ℝ)^53
        have hw : |(7793933/19531250 : ℝ)|=(7793933/19531250 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-4490852771/10000000000 : ℝ)|^69 ≤ (7053448094863/20000000000000 : ℝ)^53
        have hw : |(-4490852771/10000000000 : ℝ)|=(4490852771/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2207452827/5000000000 : ℝ)|^69 ≤ (8623188990729/25000000000000 : ℝ)^53
        have hw : |(2207452827/5000000000 : ℝ)|=(2207452827/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308070_s0_13 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5055015869/10000000000 : ℝ)*x 0 + (-40911133/250000000 : ℝ)*x 1 + (-2908063297/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5055015869/10000000000 : ℝ)^69 ≤ (41141513674493/100000000000000 : ℝ)^53 := by
    have hnat : (5055015869 : ℕ)^69*100000000000000^53 ≤ 41141513674493^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5055015869 10000000000 41141513674493 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (40911133/250000000 : ℝ)^69 ≤ (1895041560019/20000000000000 : ℝ)^53 := by
    have hnat : (40911133 : ℕ)^69*20000000000000^53 ≤ 1895041560019^53*250000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      40911133 250000000 1895041560019 20000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2908063297/5000000000 : ℝ)^69 ≤ (49383278513847/100000000000000 : ℝ)^53 := by
    have hnat : (2908063297 : ℕ)^69*100000000000000^53 ≤ 49383278513847^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2908063297 5000000000 49383278513847 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5055015869/10000000000 : ℝ), (-40911133/250000000 : ℝ), (-2908063297/5000000000 : ℝ)] ![(41141513674493/100000000000000 : ℝ), (1895041560019/20000000000000 : ℝ), (49383278513847/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5055015869/10000000000 : ℝ)|^69 ≤ (41141513674493/100000000000000 : ℝ)^53
        have hw : |(5055015869/10000000000 : ℝ)|=(5055015869/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-40911133/250000000 : ℝ)|^69 ≤ (1895041560019/20000000000000 : ℝ)^53
        have hw : |(-40911133/250000000 : ℝ)|=(40911133/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2908063297/5000000000 : ℝ)|^69 ≤ (49383278513847/100000000000000 : ℝ)^53
        have hw : |(-2908063297/5000000000 : ℝ)|=(2908063297/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308070_s0_14 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-1804970477/10000000000 : ℝ)*x 0 + (-992516767/2500000000 : ℝ)*x 1 + (-1671232989/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1804970477/10000000000 : ℝ)^69 ≤ (5382428276267/50000000000000 : ℝ)^53 := by
    have hnat : (1804970477 : ℕ)^69*50000000000000^53 ≤ 5382428276267^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1804970477 10000000000 5382428276267 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (992516767/2500000000 : ℝ)^69 ≤ (30038636217893/100000000000000 : ℝ)^53 := by
    have hnat : (992516767 : ℕ)^69*100000000000000^53 ≤ 30038636217893^53*2500000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      992516767 2500000000 30038636217893 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1671232989/2500000000 : ℝ)^69 ≤ (59196507215077/100000000000000 : ℝ)^53 := by
    have hnat : (1671232989 : ℕ)^69*100000000000000^53 ≤ 59196507215077^53*2500000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1671232989 2500000000 59196507215077 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1804970477/10000000000 : ℝ), (-992516767/2500000000 : ℝ), (-1671232989/2500000000 : ℝ)] ![(5382428276267/50000000000000 : ℝ), (30038636217893/100000000000000 : ℝ), (59196507215077/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1804970477/10000000000 : ℝ)|^69 ≤ (5382428276267/50000000000000 : ℝ)^53
        have hw : |(-1804970477/10000000000 : ℝ)|=(1804970477/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-992516767/2500000000 : ℝ)|^69 ≤ (30038636217893/100000000000000 : ℝ)^53
        have hw : |(-992516767/2500000000 : ℝ)|=(992516767/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1671232989/2500000000 : ℝ)|^69 ≤ (59196507215077/100000000000000 : ℝ)^53
        have hw : |(-1671232989/2500000000 : ℝ)|=(1671232989/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308070_s0_15 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (6403046029/10000000000 : ℝ)*x 0 + (4465681717/10000000000 : ℝ)*x 1 + (-788005279/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6403046029/10000000000 : ℝ)^69 ≤ (55967679742893/100000000000000 : ℝ)^53 := by
    have hnat : (6403046029 : ℕ)^69*100000000000000^53 ≤ 55967679742893^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6403046029 10000000000 55967679742893 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4465681717/10000000000 : ℝ)^69 ≤ (7002022512711/20000000000000 : ℝ)^53 := by
    have hnat : (4465681717 : ℕ)^69*20000000000000^53 ≤ 7002022512711^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4465681717 10000000000 7002022512711 20000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (788005279/5000000000 : ℝ)^69 ≤ (9022207683637/100000000000000 : ℝ)^53 := by
    have hnat : (788005279 : ℕ)^69*100000000000000^53 ≤ 9022207683637^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      788005279 5000000000 9022207683637 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6403046029/10000000000 : ℝ), (4465681717/10000000000 : ℝ), (-788005279/5000000000 : ℝ)] ![(55967679742893/100000000000000 : ℝ), (7002022512711/20000000000000 : ℝ), (9022207683637/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6403046029/10000000000 : ℝ)|^69 ≤ (55967679742893/100000000000000 : ℝ)^53
        have hw : |(6403046029/10000000000 : ℝ)|=(6403046029/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4465681717/10000000000 : ℝ)|^69 ≤ (7002022512711/20000000000000 : ℝ)^53
        have hw : |(4465681717/10000000000 : ℝ)|=(4465681717/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-788005279/5000000000 : ℝ)|^69 ≤ (9022207683637/100000000000000 : ℝ)^53
        have hw : |(-788005279/5000000000 : ℝ)|=(788005279/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308070_s0_16 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1059264259/2500000000 : ℝ)*x 0 + (-2508137211/5000000000 : ℝ)*x 1 + (3613360463/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1059264259/2500000000 : ℝ)^69 ≤ (4086861912897/12500000000000 : ℝ)^53 := by
    have hnat : (1059264259 : ℕ)^69*12500000000000^53 ≤ 4086861912897^53*2500000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1059264259 2500000000 4086861912897 12500000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2508137211/5000000000 : ℝ)^69 ≤ (407314954049/1000000000000 : ℝ)^53 := by
    have hnat : (2508137211 : ℕ)^69*1000000000000^53 ≤ 407314954049^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2508137211 5000000000 407314954049 1000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3613360463/10000000000 : ℝ)^69 ≤ (13286804637681/50000000000000 : ℝ)^53 := by
    have hnat : (3613360463 : ℕ)^69*50000000000000^53 ≤ 13286804637681^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3613360463 10000000000 13286804637681 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1059264259/2500000000 : ℝ), (-2508137211/5000000000 : ℝ), (3613360463/10000000000 : ℝ)] ![(4086861912897/12500000000000 : ℝ), (407314954049/1000000000000 : ℝ), (13286804637681/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1059264259/2500000000 : ℝ)|^69 ≤ (4086861912897/12500000000000 : ℝ)^53
        have hw : |(1059264259/2500000000 : ℝ)|=(1059264259/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2508137211/5000000000 : ℝ)|^69 ≤ (407314954049/1000000000000 : ℝ)^53
        have hw : |(-2508137211/5000000000 : ℝ)|=(2508137211/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3613360463/10000000000 : ℝ)|^69 ≤ (13286804637681/50000000000000 : ℝ)^53
        have hw : |(3613360463/10000000000 : ℝ)|=(3613360463/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308070_s0_20 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (149427337/312500000 : ℝ)*x 0 + (-1745745017/10000000000 : ℝ)*x 1 + (-9374727/15625000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (149427337/312500000 : ℝ)^69 ≤ (19134604233567/50000000000000 : ℝ)^53 := by
    have hnat : (149427337 : ℕ)^69*50000000000000^53 ≤ 19134604233567^53*312500000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      149427337 312500000 19134604233567 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1745745017/10000000000 : ℝ)^69 ≤ (82458383461/800000000000 : ℝ)^53 := by
    have hnat : (1745745017 : ℕ)^69*800000000000^53 ≤ 82458383461^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1745745017 10000000000 82458383461 800000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (9374727/15625000 : ℝ)^69 ≤ (1606984174519/3125000000000 : ℝ)^53 := by
    have hnat : (9374727 : ℕ)^69*3125000000000^53 ≤ 1606984174519^53*15625000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      9374727 15625000 1606984174519 3125000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(149427337/312500000 : ℝ), (-1745745017/10000000000 : ℝ), (-9374727/15625000 : ℝ)] ![(19134604233567/50000000000000 : ℝ), (82458383461/800000000000 : ℝ), (1606984174519/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(149427337/312500000 : ℝ)|^69 ≤ (19134604233567/50000000000000 : ℝ)^53
        have hw : |(149427337/312500000 : ℝ)|=(149427337/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1745745017/10000000000 : ℝ)|^69 ≤ (82458383461/800000000000 : ℝ)^53
        have hw : |(-1745745017/10000000000 : ℝ)|=(1745745017/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-9374727/15625000 : ℝ)|^69 ≤ (1606984174519/3125000000000 : ℝ)^53
        have hw : |(-9374727/15625000 : ℝ)|=(9374727/15625000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308070_s0_21 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-1641626399/10000000000 : ℝ)*x 0 + (-4632171521/10000000000 : ℝ)*x 1 + (-776093243/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1641626399/10000000000 : ℝ)^69 ≤ (2378570453471/25000000000000 : ℝ)^53 := by
    have hnat : (1641626399 : ℕ)^69*25000000000000^53 ≤ 2378570453471^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1641626399 10000000000 2378570453471 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4632171521/10000000000 : ℝ)^69 ≤ (36718880076537/100000000000000 : ℝ)^53 := by
    have hnat : (4632171521 : ℕ)^69*100000000000000^53 ≤ 36718880076537^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4632171521 10000000000 36718880076537 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (776093243/1250000000 : ℝ)^69 ≤ (53766838097193/100000000000000 : ℝ)^53 := by
    have hnat : (776093243 : ℕ)^69*100000000000000^53 ≤ 53766838097193^53*1250000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      776093243 1250000000 53766838097193 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1641626399/10000000000 : ℝ), (-4632171521/10000000000 : ℝ), (-776093243/1250000000 : ℝ)] ![(2378570453471/25000000000000 : ℝ), (36718880076537/100000000000000 : ℝ), (53766838097193/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1641626399/10000000000 : ℝ)|^69 ≤ (2378570453471/25000000000000 : ℝ)^53
        have hw : |(-1641626399/10000000000 : ℝ)|=(1641626399/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-4632171521/10000000000 : ℝ)|^69 ≤ (36718880076537/100000000000000 : ℝ)^53
        have hw : |(-4632171521/10000000000 : ℝ)|=(4632171521/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-776093243/1250000000 : ℝ)|^69 ≤ (53766838097193/100000000000000 : ℝ)^53
        have hw : |(-776093243/1250000000 : ℝ)|=(776093243/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308070_s0_22 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (420863301/625000000 : ℝ)*x 0 + (2005676903/5000000000 : ℝ)*x 1 + (-419623103/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (420863301/625000000 : ℝ)^69 ≤ (29880325241979/50000000000000 : ℝ)^53 := by
    have hnat : (420863301 : ℕ)^69*50000000000000^53 ≤ 29880325241979^53*625000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      420863301 625000000 29880325241979 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2005676903/5000000000 : ℝ)^69 ≤ (30445965576977/100000000000000 : ℝ)^53 := by
    have hnat : (2005676903 : ℕ)^69*100000000000000^53 ≤ 30445965576977^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2005676903 5000000000 30445965576977 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (419623103/2500000000 : ℝ)^69 ≤ (9793383934449/100000000000000 : ℝ)^53 := by
    have hnat : (419623103 : ℕ)^69*100000000000000^53 ≤ 9793383934449^53*2500000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      419623103 2500000000 9793383934449 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(420863301/625000000 : ℝ), (2005676903/5000000000 : ℝ), (-419623103/2500000000 : ℝ)] ![(29880325241979/50000000000000 : ℝ), (30445965576977/100000000000000 : ℝ), (9793383934449/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(420863301/625000000 : ℝ)|^69 ≤ (29880325241979/50000000000000 : ℝ)^53
        have hw : |(420863301/625000000 : ℝ)|=(420863301/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2005676903/5000000000 : ℝ)|^69 ≤ (30445965576977/100000000000000 : ℝ)^53
        have hw : |(2005676903/5000000000 : ℝ)|=(2005676903/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-419623103/2500000000 : ℝ)|^69 ≤ (9793383934449/100000000000000 : ℝ)^53
        have hw : |(-419623103/2500000000 : ℝ)|=(419623103/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308070_s0_23 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3520239307/10000000000 : ℝ)*x 0 + (-5176009477/10000000000 : ℝ)*x 1 + (4156338461/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3520239307/10000000000 : ℝ)^69 ≤ (1284275875179/5000000000000 : ℝ)^53 := by
    have hnat : (3520239307 : ℕ)^69*5000000000000^53 ≤ 1284275875179^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3520239307 10000000000 1284275875179 5000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5176009477/10000000000 : ℝ)^69 ≤ (1325879242203/3125000000000 : ℝ)^53 := by
    have hnat : (5176009477 : ℕ)^69*3125000000000^53 ≤ 1325879242203^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5176009477 10000000000 1325879242203 3125000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4156338461/10000000000 : ℝ)^69 ≤ (31886346740887/100000000000000 : ℝ)^53 := by
    have hnat : (4156338461 : ℕ)^69*100000000000000^53 ≤ 31886346740887^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4156338461 10000000000 31886346740887 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3520239307/10000000000 : ℝ), (-5176009477/10000000000 : ℝ), (4156338461/10000000000 : ℝ)] ![(1284275875179/5000000000000 : ℝ), (1325879242203/3125000000000 : ℝ), (31886346740887/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3520239307/10000000000 : ℝ)|^69 ≤ (1284275875179/5000000000000 : ℝ)^53
        have hw : |(3520239307/10000000000 : ℝ)|=(3520239307/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-5176009477/10000000000 : ℝ)|^69 ≤ (1325879242203/3125000000000 : ℝ)^53
        have hw : |(-5176009477/10000000000 : ℝ)|=(5176009477/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4156338461/10000000000 : ℝ)|^69 ≤ (31886346740887/100000000000000 : ℝ)^53
        have hw : |(4156338461/10000000000 : ℝ)|=(4156338461/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308070_s0_27 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2977102357/5000000000 : ℝ)*x 0 + (-369654721/2000000000 : ℝ)*x 1 + (-2377075373/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2977102357/5000000000 : ℝ)^69 ≤ (2545751652831/5000000000000 : ℝ)^53 := by
    have hnat : (2977102357 : ℕ)^69*5000000000000^53 ≤ 2545751652831^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2977102357 5000000000 2545751652831 5000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (369654721/2000000000 : ℝ)^69 ≤ (11102292882511/100000000000000 : ℝ)^53 := by
    have hnat : (369654721 : ℕ)^69*100000000000000^53 ≤ 11102292882511^53*2000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      369654721 2000000000 11102292882511 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2377075373/5000000000 : ℝ)^69 ≤ (37982674043051/100000000000000 : ℝ)^53 := by
    have hnat : (2377075373 : ℕ)^69*100000000000000^53 ≤ 37982674043051^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2377075373 5000000000 37982674043051 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2977102357/5000000000 : ℝ), (-369654721/2000000000 : ℝ), (-2377075373/5000000000 : ℝ)] ![(2545751652831/5000000000000 : ℝ), (11102292882511/100000000000000 : ℝ), (37982674043051/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2977102357/5000000000 : ℝ)|^69 ≤ (2545751652831/5000000000000 : ℝ)^53
        have hw : |(2977102357/5000000000 : ℝ)|=(2977102357/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-369654721/2000000000 : ℝ)|^69 ≤ (11102292882511/100000000000000 : ℝ)^53
        have hw : |(-369654721/2000000000 : ℝ)|=(369654721/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2377075373/5000000000 : ℝ)|^69 ≤ (37982674043051/100000000000000 : ℝ)^53
        have hw : |(-2377075373/5000000000 : ℝ)|=(2377075373/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308070_s1_0 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-3421218609/10000000000 : ℝ)*x 0 + (-829989351/2000000000 : ℝ)*x 1 + (-526950167/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3421218609/10000000000 : ℝ)^69 ≤ (38670180143/156250000000 : ℝ)^53 := by
    have hnat : (3421218609 : ℕ)^69*156250000000^53 ≤ 38670180143^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3421218609 10000000000 38670180143 156250000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (829989351/2000000000 : ℝ)^69 ≤ (31822522888863/100000000000000 : ℝ)^53 := by
    have hnat : (829989351 : ℕ)^69*100000000000000^53 ≤ 31822522888863^53*2000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      829989351 2000000000 31822522888863 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (526950167/1000000000 : ℝ)^69 ≤ (8685712360037/20000000000000 : ℝ)^53 := by
    have hnat : (526950167 : ℕ)^69*20000000000000^53 ≤ 8685712360037^53*1000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      526950167 1000000000 8685712360037 20000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-3421218609/10000000000 : ℝ), (-829989351/2000000000 : ℝ), (-526950167/1000000000 : ℝ)] ![(38670180143/156250000000 : ℝ), (31822522888863/100000000000000 : ℝ), (8685712360037/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-3421218609/10000000000 : ℝ)|^69 ≤ (38670180143/156250000000 : ℝ)^53
        have hw : |(-3421218609/10000000000 : ℝ)|=(3421218609/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-829989351/2000000000 : ℝ)|^69 ≤ (31822522888863/100000000000000 : ℝ)^53
        have hw : |(-829989351/2000000000 : ℝ)|=(829989351/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-526950167/1000000000 : ℝ)|^69 ≤ (8685712360037/20000000000000 : ℝ)^53
        have hw : |(-526950167/1000000000 : ℝ)|=(526950167/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308070_s1_1 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5268634697/10000000000 : ℝ)*x 0 + (518897867/1250000000 : ℝ)*x 1 + (-1710447931/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5268634697/10000000000 : ℝ)^69 ≤ (43419259852159/100000000000000 : ℝ)^53 := by
    have hnat : (5268634697 : ℕ)^69*100000000000000^53 ≤ 43419259852159^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5268634697 10000000000 43419259852159 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (518897867/1250000000 : ℝ)^69 ≤ (62177469451/195312500000 : ℝ)^53 := by
    have hnat : (518897867 : ℕ)^69*195312500000^53 ≤ 62177469451^53*1250000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      518897867 1250000000 62177469451 195312500000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1710447931/5000000000 : ℝ)^69 ≤ (4949175154879/20000000000000 : ℝ)^53 := by
    have hnat : (1710447931 : ℕ)^69*20000000000000^53 ≤ 4949175154879^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1710447931 5000000000 4949175154879 20000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5268634697/10000000000 : ℝ), (518897867/1250000000 : ℝ), (-1710447931/5000000000 : ℝ)] ![(43419259852159/100000000000000 : ℝ), (62177469451/195312500000 : ℝ), (4949175154879/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5268634697/10000000000 : ℝ)|^69 ≤ (43419259852159/100000000000000 : ℝ)^53
        have hw : |(5268634697/10000000000 : ℝ)|=(5268634697/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(518897867/1250000000 : ℝ)|^69 ≤ (62177469451/195312500000 : ℝ)^53
        have hw : |(518897867/1250000000 : ℝ)|=(518897867/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1710447931/5000000000 : ℝ)|^69 ≤ (4949175154879/20000000000000 : ℝ)^53
        have hw : |(-1710447931/5000000000 : ℝ)|=(1710447931/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308070_s1_2 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4010606313/10000000000 : ℝ)*x 0 + (-4864875517/10000000000 : ℝ)*x 1 + (2004516879/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4010606313/10000000000 : ℝ)^69 ≤ (6087715923509/20000000000000 : ℝ)^53 := by
    have hnat : (4010606313 : ℕ)^69*20000000000000^53 ≤ 6087715923509^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4010606313 10000000000 6087715923509 20000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4864875517/10000000000 : ℝ)^69 ≤ (19569188887599/50000000000000 : ℝ)^53 := by
    have hnat : (4864875517 : ℕ)^69*50000000000000^53 ≤ 19569188887599^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4864875517 10000000000 19569188887599 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2004516879/5000000000 : ℝ)^69 ≤ (3802880324769/12500000000000 : ℝ)^53 := by
    have hnat : (2004516879 : ℕ)^69*12500000000000^53 ≤ 3802880324769^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2004516879 5000000000 3802880324769 12500000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4010606313/10000000000 : ℝ), (-4864875517/10000000000 : ℝ), (2004516879/5000000000 : ℝ)] ![(6087715923509/20000000000000 : ℝ), (19569188887599/50000000000000 : ℝ), (3802880324769/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4010606313/10000000000 : ℝ)|^69 ≤ (6087715923509/20000000000000 : ℝ)^53
        have hw : |(4010606313/10000000000 : ℝ)|=(4010606313/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-4864875517/10000000000 : ℝ)|^69 ≤ (19569188887599/50000000000000 : ℝ)^53
        have hw : |(-4864875517/10000000000 : ℝ)|=(4864875517/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2004516879/5000000000 : ℝ)|^69 ≤ (3802880324769/12500000000000 : ℝ)^53
        have hw : |(2004516879/5000000000 : ℝ)|=(2004516879/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308070_s1_6 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (577328027/1250000000 : ℝ)*x 0 + (-3639036513/10000000000 : ℝ)*x 1 + (-924152049/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (577328027/1250000000 : ℝ)^69 ≤ (36579134190523/100000000000000 : ℝ)^53 := by
    have hnat : (577328027 : ℕ)^69*100000000000000^53 ≤ 36579134190523^53*1250000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      577328027 1250000000 36579134190523 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3639036513/10000000000 : ℝ)^69 ≤ (6704926451459/25000000000000 : ℝ)^53 := by
    have hnat : (3639036513 : ℕ)^69*25000000000000^53 ≤ 6704926451459^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3639036513 10000000000 6704926451459 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (924152049/2000000000 : ℝ)^69 ≤ (18300579989707/50000000000000 : ℝ)^53 := by
    have hnat : (924152049 : ℕ)^69*50000000000000^53 ≤ 18300579989707^53*2000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      924152049 2000000000 18300579989707 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(577328027/1250000000 : ℝ), (-3639036513/10000000000 : ℝ), (-924152049/2000000000 : ℝ)] ![(36579134190523/100000000000000 : ℝ), (6704926451459/25000000000000 : ℝ), (18300579989707/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(577328027/1250000000 : ℝ)|^69 ≤ (36579134190523/100000000000000 : ℝ)^53
        have hw : |(577328027/1250000000 : ℝ)|=(577328027/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-3639036513/10000000000 : ℝ)|^69 ≤ (6704926451459/25000000000000 : ℝ)^53
        have hw : |(-3639036513/10000000000 : ℝ)|=(3639036513/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-924152049/2000000000 : ℝ)|^69 ≤ (18300579989707/50000000000000 : ℝ)^53
        have hw : |(-924152049/2000000000 : ℝ)|=(924152049/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c308070 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (156711/100000 : ℝ) (11517/6250 : ℝ) (3861/5000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, false], ![true, true, false]]) : False := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (3861/5000 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (3861/5000 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (3861/5000 : ℝ)*P 1 ≤ ((-1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (3861/5000 : ℝ)*P 1 ≤ ((-1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((-1 : ℝ)*(X 0 0+X 2 0)) ∧ ((-1 : ℝ)*(X 0 0+X 2 0)) ≤ ((-1 : ℝ)*(X 0 2+X 2 2)) ∧ ((-1 : ℝ)*(X 0 2+X 2 2)) ≤ ((-1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((-1 : ℝ)*pair X 1 0) ∧ ((-1 : ℝ)*pair X 1 0) ≤ ((-1 : ℝ)*pair X 1 2) ∧ ((-1 : ℝ)*pair X 1 2) ≤ ((-1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (3861/5000 : ℝ)*P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (3861/5000 : ℝ)*P 2 ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((1 : ℝ)*(X 0 1+X 1 1)) ∧ ((1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((1 : ℝ)*pair X 2 1) ∧ ((1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base1 : ((1 : ℝ)*N 0+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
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
  have s0_pow0 : (1 : ℝ) ^ (17/4 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^17 ≤ (1 : ℝ)^4 := by
      have hnat : (1 : ℕ)^17*1^4 ≤ 1^4*1^17 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 17 4 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s0_corner0a : (2 : ℝ) ≤ (11771466939089177/10000000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (2 : ℝ)^4 ≤ (11771466939089177/10000000000000000 : ℝ)^17 := by
      have hnat : (2 : ℕ)^4*10000000000000000^17 ≤ 11771466939089177^17*1^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 11771466939089177 10000000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11771466939089177/10000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s0_corner0b : (3 : ℝ) ≤ (12949822766824881/10000000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (3 : ℝ)^4 ≤ (12949822766824881/10000000000000000 : ℝ)^17 := by
      have hnat : (3 : ℕ)^4*10000000000000000^17 ≤ 12949822766824881^17*1^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 12949822766824881 10000000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (12949822766824881/10000000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have major_s0_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(1771466939089177/10000000000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(147294478466963/1250000000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (17/4 : ℝ)) (rho := (1 : ℝ)) (alpha := (1771466939089177/10000000000000000 : ℝ)) (beta := (147294478466963/1250000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow0,s0_corner0a]) (by linarith only [s0_pow0,s0_corner0b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, false], ![true, true, false]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (1 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order0.2.2])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(1771466939089177/10000000000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(147294478466963/1250000000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s0_pow1 : (1 : ℝ) ^ (17/4 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^17 ≤ (1 : ℝ)^4 := by
      have hnat : (1 : ℕ)^17*1^4 ≤ 1^4*1^17 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 17 4 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s0_corner1a : (2 : ℝ) ≤ (11771466939089177/10000000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (2 : ℝ)^4 ≤ (11771466939089177/10000000000000000 : ℝ)^17 := by
      have hnat : (2 : ℕ)^4*10000000000000000^17 ≤ 11771466939089177^17*1^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 11771466939089177 10000000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11771466939089177/10000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s0_corner1b : (3 : ℝ) ≤ (12949822766824881/10000000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (3 : ℝ)^4 ≤ (12949822766824881/10000000000000000 : ℝ)^17 := by
      have hnat : (3 : ℕ)^4*10000000000000000^17 ≤ 12949822766824881^17*1^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 12949822766824881 10000000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (12949822766824881/10000000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have major_s0_1 : P 1 ≤ ((-1 : ℝ)*(X 0 1+X 2 1))+(1771466939089177/10000000000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2))+(147294478466963/1250000000000000 : ℝ)*((-1 : ℝ)*(X 0 0+X 2 0)) := by
    have hh := chart_majorant (a := (17/4 : ℝ)) (rho := (1 : ℝ)) (alpha := (1771466939089177/10000000000000000 : ℝ)) (beta := (147294478466963/1250000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow1,s0_corner1a]) (by linarith only [s0_pow1,s0_corner1b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, false], ![true, true, false]] hX 1 (by
        change ((-1 : ℝ)*pair X 1 2) ≤ (1 : ℝ)*((-1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order1.2.2])
    change lpNorm p (pair X 1) ≤ ((-1 : ℝ)*pair X 1 1)+(1771466939089177/10000000000000000 : ℝ)*((-1 : ℝ)*pair X 1 2)+(147294478466963/1250000000000000 : ℝ)*((-1 : ℝ)*pair X 1 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s0_pow2 : (1 : ℝ) ^ (17/4 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^17 ≤ (1 : ℝ)^4 := by
      have hnat : (1 : ℕ)^17*1^4 ≤ 1^4*1^17 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 17 4 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s0_corner2a : (2 : ℝ) ≤ (11771466939089177/10000000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (2 : ℝ)^4 ≤ (11771466939089177/10000000000000000 : ℝ)^17 := by
      have hnat : (2 : ℕ)^4*10000000000000000^17 ≤ 11771466939089177^17*1^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 11771466939089177 10000000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11771466939089177/10000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s0_corner2b : (3 : ℝ) ≤ (12949822766824881/10000000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (3 : ℝ)^4 ≤ (12949822766824881/10000000000000000 : ℝ)^17 := by
      have hnat : (3 : ℕ)^4*10000000000000000^17 ≤ 12949822766824881^17*1^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 12949822766824881 10000000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (12949822766824881/10000000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have major_s0_2 : P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2))+(1771466939089177/10000000000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(147294478466963/1250000000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (17/4 : ℝ)) (rho := (1 : ℝ)) (alpha := (1771466939089177/10000000000000000 : ℝ)) (beta := (147294478466963/1250000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow2,s0_corner2a]) (by linarith only [s0_pow2,s0_corner2b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, false], ![true, true, false]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (1 : ℝ)*((-1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order2.2.2])
    change lpNorm p (pair X 2) ≤ ((-1 : ℝ)*pair X 2 2)+(1771466939089177/10000000000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(147294478466963/1250000000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s0_0 : ((-417593577/2000000000 : ℝ)*X 0 0+(-2157171633/5000000000 : ℝ)*X 0 1+(-6186322063/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c308070_s0_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_1 : ((773290247/1250000000 : ℝ)*X 1 0+(2157171651/5000000000 : ℝ)*X 1 1+(-2087967961/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c308070_s0_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_6 : ((5221507429/10000000000 : ℝ)*X 0 0+(-278673563/1250000000 : ℝ)*X 0 1+(-2610753773/5000000000 : ℝ)*X 0 2+(5221507429/10000000000 : ℝ)*X 1 0+(-278673563/1250000000 : ℝ)*X 1 1+(-2610753773/5000000000 : ℝ)*X 1 2+(5221507429/10000000000 : ℝ)*X 2 0+(-278673563/1250000000 : ℝ)*X 2 1+(-2610753773/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c308070_s0_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_7 : ((-1933046347/10000000000 : ℝ)*X 0 0+(-945659781/2000000000 : ℝ)*X 0 1+(-1183669611/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c308070_s0_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_8 : ((6156483613/10000000000 : ℝ)*X 1 0+(2349818083/5000000000 : ℝ)*X 1 1+(-813560919/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c308070_s0_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_9 : ((7793933/19531250 : ℝ)*X 2 0+(-4490852771/10000000000 : ℝ)*X 2 1+(2207452827/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c308070_s0_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_13 : ((5055015869/10000000000 : ℝ)*X 0 0+(-40911133/250000000 : ℝ)*X 0 1+(-2908063297/5000000000 : ℝ)*X 0 2+(5055015869/10000000000 : ℝ)*X 1 0+(-40911133/250000000 : ℝ)*X 1 1+(-2908063297/5000000000 : ℝ)*X 1 2+(5055015869/10000000000 : ℝ)*X 2 0+(-40911133/250000000 : ℝ)*X 2 1+(-2908063297/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c308070_s0_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_14 : ((-1804970477/10000000000 : ℝ)*X 0 0+(-992516767/2500000000 : ℝ)*X 0 1+(-1671232989/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c308070_s0_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_15 : ((6403046029/10000000000 : ℝ)*X 1 0+(4465681717/10000000000 : ℝ)*X 1 1+(-788005279/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c308070_s0_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_16 : ((1059264259/2500000000 : ℝ)*X 2 0+(-2508137211/5000000000 : ℝ)*X 2 1+(3613360463/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c308070_s0_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_20 : ((149427337/312500000 : ℝ)*X 0 0+(-1745745017/10000000000 : ℝ)*X 0 1+(-9374727/15625000 : ℝ)*X 0 2+(149427337/312500000 : ℝ)*X 1 0+(-1745745017/10000000000 : ℝ)*X 1 1+(-9374727/15625000 : ℝ)*X 1 2+(149427337/312500000 : ℝ)*X 2 0+(-1745745017/10000000000 : ℝ)*X 2 1+(-9374727/15625000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c308070_s0_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_21 : ((-1641626399/10000000000 : ℝ)*X 0 0+(-4632171521/10000000000 : ℝ)*X 0 1+(-776093243/1250000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c308070_s0_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_22 : ((420863301/625000000 : ℝ)*X 1 0+(2005676903/5000000000 : ℝ)*X 1 1+(-419623103/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c308070_s0_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_23 : ((3520239307/10000000000 : ℝ)*X 2 0+(-5176009477/10000000000 : ℝ)*X 2 1+(4156338461/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c308070_s0_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_27 : ((2977102357/5000000000 : ℝ)*X 0 0+(-369654721/2000000000 : ℝ)*X 0 1+(-2377075373/5000000000 : ℝ)*X 0 2+(2977102357/5000000000 : ℝ)*X 1 0+(-369654721/2000000000 : ℝ)*X 1 1+(-2377075373/5000000000 : ℝ)*X 1 2+(2977102357/5000000000 : ℝ)*X 2 0+(-369654721/2000000000 : ℝ)*X 2 1+(-2377075373/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c308070_s0_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s0_0 : (0 : ℝ) ≤ ((7553/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(7553/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (6817306158096742762653/625000000000000000000000000 : ℝ) := by norm_num
    linear_combination (2709361929159/1000000000000 : ℝ)*(base39) + (178999/250000000000 : ℝ)*(base49) + (313125264797/250000000000 : ℝ)*(base59) + (2340237672387/250000000000 : ℝ)*(major_s0_0) + (2340237672387/250000000000 : ℝ)*(major_s0_1) + (2340237672387/250000000000 : ℝ)*(major_s0_2) + (54553409/1000000000000 : ℝ)*(sp_s0_1) + (23037239/250000000000 : ℝ)*(sp_s0_6) + (12748389455493/1000000000000 : ℝ)*(sp_s0_7) + (12748458622303/1000000000000 : ℝ)*(sp_s0_8) + (398391036741/31250000000 : ℝ)*(sp_s0_9) + (2986533445391/500000000000 : ℝ)*(sp_s0_13) + (112763873/500000000000 : ℝ)*(sp_s0_20) + (123720219/1000000000000 : ℝ)*(sp_s0_21) + (5973384567483/1000000000000 : ℝ)*(f.failure) + (398391036741/31250000000 : ℝ)*(f.sum) + (358021044849949/2500000000000000000000000000 : ℝ)*base62 + (20508259663181/312500000000000000000000000 : ℝ)*base65 + (2020550500294501/2500000000000000000000000000 : ℝ)*base67 + (1897713563794501/2500000000000000000000000000 : ℝ)*base68 + (395656889239053/2500000000000000000000000000 : ℝ)*base70 + (99657550819431/312500000000000000000000000 : ℝ)*base73 + (96498262413181/312500000000000000000000000 : ℝ)*base74 + (913308727955499/2500000000000000000000000000 : ℝ)*base77 + (426982700349949/2500000000000000000000000000 : ℝ)*base79 + (28413/100000000000000000 : ℝ)*base87 + (28413/100000000000000000 : ℝ)*base89 + (28413/100000000000000000 : ℝ)*base91 + (1/1000000000000 : ℝ)*base93 + hcertificate_margin
  have ratio_s0_1 : (0 : ℝ) ≤ ((-24369/100000 : ℝ)*X 0 1+(1 : ℝ)*X 0 2+(-24369/100000 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (27404864522860911/2000000000000000000000 : ℝ) := by norm_num
    linear_combination (306438805739/125000000000 : ℝ)*(base39) + (347555445871/200000000000 : ℝ)*(base59) + (134558724453/15625000000 : ℝ)*(major_s0_0) + (134558724453/15625000000 : ℝ)*(major_s0_1) + (134558724453/15625000000 : ℝ)*(major_s0_2) + (19932001/125000000000 : ℝ)*(sp_s0_0) + (189939889/1000000000000 : ℝ)*(sp_s0_1) + (60254239/1000000000000 : ℝ)*(sp_s0_9) + (16014473/125000000000 : ℝ)*(sp_s0_13) + (11728040721381/1000000000000 : ℝ)*(sp_s0_14) + (2345581063787/200000000000 : ℝ)*(sp_s0_15) + (234562798463/20000000000 : ℝ)*(sp_s0_16) + (549518386933/100000000000 : ℝ)*(sp_s0_20) + (20983713/200000000000 : ℝ)*(sp_s0_22) + (2747655992557/500000000000 : ℝ)*(f.failure) + (11728200177389/1000000000000 : ℝ)*(f.sum) + (13802254204553/78125000000000000000000000 : ℝ)*base62 + (9357288530669/78125000000000000000000000 : ℝ)*base64 + (89092146357681/156250000000000000000000000 : ℝ)*base66 + (48352620061653/78125000000000000000000000 : ℝ)*base69 + (827688717281/1220703125000000000000000 : ℝ)*base71 + (51547695670713/156250000000000000000000000 : ℝ)*base72 + (7585944722511/19531250000000000000000000 : ℝ)*base75 + (9113964332243/19531250000000000000000000 : ℝ)*base76 + (36008526237231/156250000000000000000000000 : ℝ)*base79 + (27/50000000000000000 : ℝ)*base87 + (27/50000000000000000 : ℝ)*base89 + (27/50000000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s0_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-23541/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-23541/100000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (10540452216130736747631/2500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (83942955061/31250000000 : ℝ)*(base39) + (19021976243/100000000000 : ℝ)*(base49) + (556345359099/500000000000 : ℝ)*(base59) + (4171275890949/500000000000 : ℝ)*(major_s0_0) + (4171275890949/500000000000 : ℝ)*(major_s0_1) + (4171275890949/500000000000 : ℝ)*(major_s0_2) + (3516513/1000000000000 : ℝ)*(sp_s0_0) + (12138581/500000000000 : ℝ)*(sp_s0_6) + (78824467/1000000000000 : ℝ)*(sp_s0_7) + (15913213/1000000000000 : ℝ)*(sp_s0_16) + (11361493209907/1000000000000 : ℝ)*(sp_s0_21) + (11361575550887/1000000000000 : ℝ)*(sp_s0_22) + (5680779818837/500000000000 : ℝ)*(sp_s0_23) + (106470046607/20000000000 : ℝ)*(sp_s0_27) + (665440825939/125000000000 : ℝ)*(f.failure) + (11361575550887/1000000000000 : ℝ)*(f.sum) + (252630114915877/5000000000000000000000000000 : ℝ)*base63 + (338950739592887/625000000000000000000000000 : ℝ)*base65 + (2749725143841027/5000000000000000000000000000 : ℝ)*base67 + (2512331856841027/5000000000000000000000000000 : ℝ)*base68 + (573311126097931/5000000000000000000000000000 : ℝ)*base70 + (356806924467887/625000000000000000000000000 : ℝ)*base73 + (242706923717887/625000000000000000000000000 : ℝ)*base74 + (2115671129158973/5000000000000000000000000000 : ℝ)*base77 + (492926769084123/5000000000000000000000000000 : ℝ)*base79 + (1629/12500000000000000 : ℝ)*base87 + (1629/12500000000000000 : ℝ)*base89 + (1629/12500000000000000 : ℝ)*base91 + hcertificate_margin
  have s1_pow0 : (7553/50000 : ℝ) ^ (17/4 : ℝ) ≤ (32462748828282421/100000000000000000000 : ℝ) := by
    have hpowers : (7553/50000 : ℝ)^17 ≤ (32462748828282421/100000000000000000000 : ℝ)^4 := by
      have hnat : (7553 : ℕ)^17*100000000000000000000^4 ≤ 32462748828282421^4*50000^17 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        7553 50000 32462748828282421 100000000000000000000 17 4 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (7553/50000 : ℝ)) (X := (32462748828282421/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s1_corner0a : (100032462748828282421/100000000000000000000 : ℝ) ≤ (2000152746918811/2000000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (100032462748828282421/100000000000000000000 : ℝ)^4 ≤ (2000152746918811/2000000000000000 : ℝ)^17 := by
      have hnat : (100032462748828282421 : ℕ)^4*2000000000000000^17 ≤ 2000152746918811^17*100000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100032462748828282421 100000000000000000000 2000152746918811 2000000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2000152746918811/2000000000000000 : ℝ)) (X := (100032462748828282421/100000000000000000000 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s1_corner0b : (50032462748828282421/50000000000000000000 : ℝ) ≤ (10001527279680197/10000000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (50032462748828282421/50000000000000000000 : ℝ)^4 ≤ (10001527279680197/10000000000000000 : ℝ)^17 := by
      have hnat : (50032462748828282421 : ℕ)^4*10000000000000000^17 ≤ 10001527279680197^17*50000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50032462748828282421 50000000000000000000 10001527279680197 10000000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001527279680197/10000000000000000 : ℝ)) (X := (50032462748828282421/50000000000000000000 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have major_s1_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(152746918811/302120000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(381772543071/755300000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (17/4 : ℝ)) (rho := (7553/50000 : ℝ)) (alpha := (152746918811/302120000000000 : ℝ)) (beta := (381772543071/755300000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow0,s1_corner0a]) (by linarith only [s1_pow0,s1_corner0b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, false], ![true, true, false]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (7553/50000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(152746918811/302120000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(381772543071/755300000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow1 : (24369/100000 : ℝ) ^ (17/4 : ℝ) ≤ (123888291316589897/50000000000000000000 : ℝ) := by
    have hpowers : (24369/100000 : ℝ)^17 ≤ (123888291316589897/50000000000000000000 : ℝ)^4 := by
      have hnat : (24369 : ℕ)^17*50000000000000000000^4 ≤ 123888291316589897^4*100000^17 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        24369 100000 123888291316589897 50000000000000000000 17 4 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (24369/100000 : ℝ)) (X := (123888291316589897/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s1_corner1a : (50123888291316589897/50000000000000000000 : ℝ) ≤ (1250728065251009/1250000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (50123888291316589897/50000000000000000000 : ℝ)^4 ≤ (1250728065251009/1250000000000000 : ℝ)^17 := by
      have hnat : (50123888291316589897 : ℕ)^4*1250000000000000^17 ≤ 1250728065251009^17*50000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50123888291316589897 50000000000000000000 1250728065251009 1250000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1250728065251009/1250000000000000 : ℝ)) (X := (50123888291316589897/50000000000000000000 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s1_corner1b : (25123888291316589897/25000000000000000000 : ℝ) ≤ (5005819022795781/5000000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (25123888291316589897/25000000000000000000 : ℝ)^4 ≤ (5005819022795781/5000000000000000 : ℝ)^17 := by
      have hnat : (25123888291316589897 : ℕ)^4*5000000000000000^17 ≤ 5005819022795781^17*25000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25123888291316589897 25000000000000000000 5005819022795781 5000000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5005819022795781/5000000000000000 : ℝ)) (X := (25123888291316589897/25000000000000000000 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have major_s1_1 : P 1 ≤ ((-1 : ℝ)*(X 0 1+X 2 1))+(242688417003/101537500000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2))+(581352358349/243690000000000 : ℝ)*((-1 : ℝ)*(X 0 0+X 2 0)) := by
    have hh := chart_majorant (a := (17/4 : ℝ)) (rho := (24369/100000 : ℝ)) (alpha := (242688417003/101537500000000 : ℝ)) (beta := (581352358349/243690000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow1,s1_corner1a]) (by linarith only [s1_pow1,s1_corner1b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, false], ![true, true, false]] hX 1 (by
        change ((-1 : ℝ)*pair X 1 2) ≤ (24369/100000 : ℝ)*((-1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_1])
    change lpNorm p (pair X 1) ≤ ((-1 : ℝ)*pair X 1 1)+(242688417003/101537500000000 : ℝ)*((-1 : ℝ)*pair X 1 2)+(581352358349/243690000000000 : ℝ)*((-1 : ℝ)*pair X 1 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow2 : (23541/100000 : ℝ) ^ (17/4 : ℝ) ≤ (21392219993771329/10000000000000000000 : ℝ) := by
    have hpowers : (23541/100000 : ℝ)^17 ≤ (21392219993771329/10000000000000000000 : ℝ)^4 := by
      have hnat : (23541 : ℕ)^17*10000000000000000000^4 ≤ 21392219993771329^4*100000^17 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        23541 100000 21392219993771329 10000000000000000000 17 4 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (23541/100000 : ℝ)) (X := (21392219993771329/10000000000000000000 : ℝ)) (by norm_num) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s1_corner2a : (10021392219993771329/10000000000000000000 : ℝ) ≤ (2001005870328173/2000000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (10021392219993771329/10000000000000000000 : ℝ)^4 ≤ (2001005870328173/2000000000000000 : ℝ)^17 := by
      have hnat : (10021392219993771329 : ℕ)^4*2000000000000000^17 ≤ 2001005870328173^17*10000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10021392219993771329 10000000000000000000 2001005870328173 2000000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2001005870328173/2000000000000000 : ℝ)) (X := (10021392219993771329/10000000000000000000 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s1_corner2b : (5021392219993771329/5000000000000000000 : ℝ) ≤ (5005025250069531/5000000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (5021392219993771329/5000000000000000000 : ℝ)^4 ≤ (5005025250069531/5000000000000000 : ℝ)^17 := by
      have hnat : (5021392219993771329 : ℕ)^4*5000000000000000^17 ≤ 5005025250069531^17*5000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5021392219993771329 5000000000000000000 5005025250069531 5000000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5005025250069531/5000000000000000 : ℝ)) (X := (5021392219993771329/5000000000000000000 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have major_s1_2 : P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2))+(335290109391/156940000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(5021148498197/2354100000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (17/4 : ℝ)) (rho := (23541/100000 : ℝ)) (alpha := (335290109391/156940000000000 : ℝ)) (beta := (5021148498197/2354100000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow2,s1_corner2a]) (by linarith only [s1_pow2,s1_corner2b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, false], ![true, true, false]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (23541/100000 : ℝ)*((-1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_2])
    change lpNorm p (pair X 2) ≤ ((-1 : ℝ)*pair X 2 2)+(335290109391/156940000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(5021148498197/2354100000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s1_0 : ((-3421218609/10000000000 : ℝ)*X 0 0+(-829989351/2000000000 : ℝ)*X 0 1+(-526950167/1000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c308070_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_1 : ((5268634697/10000000000 : ℝ)*X 1 0+(518897867/1250000000 : ℝ)*X 1 1+(-1710447931/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c308070_s1_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_2 : ((4010606313/10000000000 : ℝ)*X 2 0+(-4864875517/10000000000 : ℝ)*X 2 1+(2004516879/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c308070_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_6 : ((577328027/1250000000 : ℝ)*X 0 0+(-3639036513/10000000000 : ℝ)*X 0 1+(-924152049/2000000000 : ℝ)*X 0 2+(577328027/1250000000 : ℝ)*X 1 0+(-3639036513/10000000000 : ℝ)*X 1 1+(-924152049/2000000000 : ℝ)*X 1 2+(577328027/1250000000 : ℝ)*X 2 0+(-3639036513/10000000000 : ℝ)*X 2 1+(-924152049/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c308070_s1_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have hsep : (-320133/50000 : ℝ) < ((-156711/100000 : ℝ)*P 0+(-156711/100000 : ℝ)*P 1+(-156711/100000 : ℝ)*P 2+(1 : ℝ)*T) := by
    have hcertificate_margin : (-320133/50000 : ℝ) < (-21707420607761258207407744628050771/3438836714950000000000000000000000 : ℝ) := by norm_num
    linear_combination (51211/62500000000 : ℝ)*(base1) + (158477/125000000000 : ℝ)*(base22) + (337491/1000000000000 : ℝ)*(base25) + (70401378733/125000000000 : ℝ)*(base39) + (17877507193/100000000000 : ℝ)*(base40) + (25762182189/100000000000 : ℝ)*(base49) + (1141679/1000000000000 : ℝ)*(base54) + (40831964181/125000000000 : ℝ)*(base59) + (156711/100000 : ℝ)*(major_s1_0) + (156711/100000 : ℝ)*(major_s1_1) + (1567108858321/1000000000000 : ℝ)*(major_s1_2) + (84165783801/40000000000 : ℝ)*(sp_s1_0) + (2104143775649/1000000000000 : ℝ)*(sp_s1_1) + (1052070514331/500000000000 : ℝ)*(sp_s1_2) + (31249938717/31250000000 : ℝ)*(sp_s1_6) + (2104143775649/1000000000000 : ℝ)*(f.sum) + (67914534273154189/254964724000000000000000000000 : ℝ)*base62 + (363165467487493/2354100000000000000000000000 : ℝ)*base64 + (3878037447731/8123000000000000000000000 : ℝ)*base66 + (29806353774847/156940000000000000000000000 : ℝ)*base68 + (1322940110402920157/2540073900000000000000000000000 : ℝ)*base70 + (19335225745973/37765000000000000000000000 : ℝ)*base72 + (1112029404653/8123000000000000000000000 : ℝ)*base74 + (21018226968561/37765000000000000000000000 : ℝ)*base76 + (84762774470591951/153382547500000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base84 + (1/1000000000000 : ℝ)*base92 + hcertificate_margin
  linarith only [hsep,f.failure]

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem coarse_distinct_p008_b033 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ))
    (c : Fin 88) (hlo : 70 ≤ c.val) (hhi : c.val < 71)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (156711/100000 : ℝ) (11517/6250 : ℝ) (3861/5000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by
  have hc : c=70 := by omega
  rcases hc with rfl
  · exact collision_c308070 p hpa (by linarith only [hpb]) X hX

end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ))
    (c : Fin 88) (hlo : 70 ≤ c.val) (hhi : c.val < 71)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (156711/100000 : ℝ) (11517/6250 : ℝ) (3861/5000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p008_b033 p hpa hpb c hlo hhi hn63 hn87 X hX

#print axioms solution

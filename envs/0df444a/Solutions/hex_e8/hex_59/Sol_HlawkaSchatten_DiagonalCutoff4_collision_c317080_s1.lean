-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c317080_s1
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T01:16:15.46729+00:00
-- url     : https://prove2.me/submissions/e4852368-f0ec-42fd-842d-cfa9a79984d9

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
theorem collision_support_c317080_s1_s1_0 (p : ℝ) (hpa : (77/16 : ℝ) ≤ p) (hpb : p ≤ (39/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-837992357/2500000000 : ℝ)*x 0 + (21722477/40000000 : ℝ)*x 1 + (183469351/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (837992357/2500000000 : ℝ)^39 ≤ (3160143825199/12500000000000 : ℝ)^31 := by
    have hnat : (837992357 : ℕ)^39*12500000000000^31 ≤ 3160143825199^31*2500000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      837992357 2500000000 3160143825199 12500000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (21722477/40000000 : ℝ)^39 ≤ (11597473542549/25000000000000 : ℝ)^31 := by
    have hnat : (21722477 : ℕ)^39*25000000000000^31 ≤ 11597473542549^31*40000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      21722477 40000000 11597473542549 25000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (183469351/500000000 : ℝ)^39 ≤ (28328955217897/100000000000000 : ℝ)^31 := by
    have hnat : (183469351 : ℕ)^39*100000000000000^31 ≤ 28328955217897^31*500000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      183469351 500000000 28328955217897 100000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (39/8 : ℝ)) 39 31 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-837992357/2500000000 : ℝ), (21722477/40000000 : ℝ), (183469351/500000000 : ℝ)] ![(3160143825199/12500000000000 : ℝ), (11597473542549/25000000000000 : ℝ), (28328955217897/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-837992357/2500000000 : ℝ)|^39 ≤ (3160143825199/12500000000000 : ℝ)^31
        have hw : |(-837992357/2500000000 : ℝ)|=(837992357/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(21722477/40000000 : ℝ)|^39 ≤ (11597473542549/25000000000000 : ℝ)^31
        have hw : |(21722477/40000000 : ℝ)|=(21722477/40000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(183469351/500000000 : ℝ)|^39 ≤ (28328955217897/100000000000000 : ℝ)^31
        have hw : |(183469351/500000000 : ℝ)|=(183469351/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c317080_s1_s1_1 (p : ℝ) (hpa : (77/16 : ℝ) ≤ p) (hpb : p ≤ (39/8 : ℝ)) (x : Fin 3 → ℝ) :
    (5851520963/10000000000 : ℝ)*x 0 + (-134317361/2000000000 : ℝ)*x 1 + (2683032353/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5851520963/10000000000 : ℝ)^39 ≤ (12739403705357/25000000000000 : ℝ)^31 := by
    have hnat : (5851520963 : ℕ)^39*25000000000000^31 ≤ 12739403705357^31*10000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5851520963 10000000000 12739403705357 25000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (134317361/2000000000 : ℝ)^39 ≤ (3345174979977/100000000000000 : ℝ)^31 := by
    have hnat : (134317361 : ℕ)^39*100000000000000^31 ≤ 3345174979977^31*2000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      134317361 2000000000 3345174979977 100000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2683032353/5000000000 : ℝ)^39 ≤ (22848605095339/50000000000000 : ℝ)^31 := by
    have hnat : (2683032353 : ℕ)^39*50000000000000^31 ≤ 22848605095339^31*5000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2683032353 5000000000 22848605095339 50000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (39/8 : ℝ)) 39 31 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5851520963/10000000000 : ℝ), (-134317361/2000000000 : ℝ), (2683032353/5000000000 : ℝ)] ![(12739403705357/25000000000000 : ℝ), (3345174979977/100000000000000 : ℝ), (22848605095339/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5851520963/10000000000 : ℝ)|^39 ≤ (12739403705357/25000000000000 : ℝ)^31
        have hw : |(5851520963/10000000000 : ℝ)|=(5851520963/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-134317361/2000000000 : ℝ)|^39 ≤ (3345174979977/100000000000000 : ℝ)^31
        have hw : |(-134317361/2000000000 : ℝ)|=(134317361/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2683032353/5000000000 : ℝ)|^39 ≤ (22848605095339/50000000000000 : ℝ)^31
        have hw : |(2683032353/5000000000 : ℝ)|=(2683032353/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c317080_s1_s1_2 (p : ℝ) (hpa : (77/16 : ℝ) ≤ p) (hpb : p ≤ (39/8 : ℝ)) (x : Fin 3 → ℝ) :
    (1557444541/5000000000 : ℝ)*x 0 + (5865960953/10000000000 : ℝ)*x 1 + (-3409856149/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1557444541/5000000000 : ℝ)^39 ≤ (23052503290283/100000000000000 : ℝ)^31 := by
    have hnat : (1557444541 : ℕ)^39*100000000000000^31 ≤ 23052503290283^31*5000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1557444541 5000000000 23052503290283 100000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5865960953/10000000000 : ℝ)^39 ≤ (51115866495417/100000000000000 : ℝ)^31 := by
    have hnat : (5865960953 : ℕ)^39*100000000000000^31 ≤ 51115866495417^31*10000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5865960953 10000000000 51115866495417 100000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3409856149/10000000000 : ℝ)^39 ≤ (6457907549357/25000000000000 : ℝ)^31 := by
    have hnat : (3409856149 : ℕ)^39*25000000000000^31 ≤ 6457907549357^31*10000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3409856149 10000000000 6457907549357 25000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (39/8 : ℝ)) 39 31 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1557444541/5000000000 : ℝ), (5865960953/10000000000 : ℝ), (-3409856149/10000000000 : ℝ)] ![(23052503290283/100000000000000 : ℝ), (51115866495417/100000000000000 : ℝ), (6457907549357/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1557444541/5000000000 : ℝ)|^39 ≤ (23052503290283/100000000000000 : ℝ)^31
        have hw : |(1557444541/5000000000 : ℝ)|=(1557444541/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5865960953/10000000000 : ℝ)|^39 ≤ (51115866495417/100000000000000 : ℝ)^31
        have hw : |(5865960953/10000000000 : ℝ)|=(5865960953/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-3409856149/10000000000 : ℝ)|^39 ≤ (6457907549357/25000000000000 : ℝ)^31
        have hw : |(-3409856149/10000000000 : ℝ)|=(3409856149/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c317080_s1_s1_7 (p : ℝ) (hpa : (77/16 : ℝ) ≤ p) (hpb : p ≤ (39/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-3373762801/10000000000 : ℝ)*x 0 + (5424845549/10000000000 : ℝ)*x 1 + (730891687/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3373762801/10000000000 : ℝ)^39 ≤ (25488111240161/100000000000000 : ℝ)^31 := by
    have hnat : (3373762801 : ℕ)^39*100000000000000^31 ≤ 25488111240161^31*10000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3373762801 10000000000 25488111240161 100000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5424845549/10000000000 : ℝ)^39 ≤ (46327854192679/100000000000000 : ℝ)^31 := by
    have hnat : (5424845549 : ℕ)^39*100000000000000^31 ≤ 46327854192679^31*10000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5424845549 10000000000 46327854192679 100000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (730891687/2000000000 : ℝ)^39 ≤ (28184034552169/100000000000000 : ℝ)^31 := by
    have hnat : (730891687 : ℕ)^39*100000000000000^31 ≤ 28184034552169^31*2000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      730891687 2000000000 28184034552169 100000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (39/8 : ℝ)) 39 31 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-3373762801/10000000000 : ℝ), (5424845549/10000000000 : ℝ), (730891687/2000000000 : ℝ)] ![(25488111240161/100000000000000 : ℝ), (46327854192679/100000000000000 : ℝ), (28184034552169/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-3373762801/10000000000 : ℝ)|^39 ≤ (25488111240161/100000000000000 : ℝ)^31
        have hw : |(-3373762801/10000000000 : ℝ)|=(3373762801/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5424845549/10000000000 : ℝ)|^39 ≤ (46327854192679/100000000000000 : ℝ)^31
        have hw : |(5424845549/10000000000 : ℝ)|=(5424845549/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(730891687/2000000000 : ℝ)|^39 ≤ (28184034552169/100000000000000 : ℝ)^31
        have hw : |(730891687/2000000000 : ℝ)|=(730891687/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c317080_s1_s1_8 (p : ℝ) (hpa : (77/16 : ℝ) ≤ p) (hpb : p ≤ (39/8 : ℝ)) (x : Fin 3 → ℝ) :
    (91034631/156250000 : ℝ)*x 0 + (-103882431/2000000000 : ℝ)*x 1 + (5477870277/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (91034631/156250000 : ℝ)^39 ≤ (3167533645001/6250000000000 : ℝ)^31 := by
    have hnat : (91034631 : ℕ)^39*6250000000000^31 ≤ 3167533645001^31*156250000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      91034631 156250000 3167533645001 6250000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (103882431/2000000000 : ℝ)^39 ≤ (605300971601/25000000000000 : ℝ)^31 := by
    have hnat : (103882431 : ℕ)^39*25000000000000^31 ≤ 605300971601^31*2000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      103882431 2000000000 605300971601 25000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5477870277/10000000000 : ℝ)^39 ≤ (46898257778317/100000000000000 : ℝ)^31 := by
    have hnat : (5477870277 : ℕ)^39*100000000000000^31 ≤ 46898257778317^31*10000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5477870277 10000000000 46898257778317 100000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (39/8 : ℝ)) 39 31 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(91034631/156250000 : ℝ), (-103882431/2000000000 : ℝ), (5477870277/10000000000 : ℝ)] ![(3167533645001/6250000000000 : ℝ), (605300971601/25000000000000 : ℝ), (46898257778317/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(91034631/156250000 : ℝ)|^39 ≤ (3167533645001/6250000000000 : ℝ)^31
        have hw : |(91034631/156250000 : ℝ)|=(91034631/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-103882431/2000000000 : ℝ)|^39 ≤ (605300971601/25000000000000 : ℝ)^31
        have hw : |(-103882431/2000000000 : ℝ)|=(103882431/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5477870277/10000000000 : ℝ)|^39 ≤ (46898257778317/100000000000000 : ℝ)^31
        have hw : |(5477870277/10000000000 : ℝ)|=(5477870277/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c317080_s1_s1_9 (p : ℝ) (hpa : (77/16 : ℝ) ≤ p) (hpb : p ≤ (39/8 : ℝ)) (x : Fin 3 → ℝ) :
    (3046194229/10000000000 : ℝ)*x 0 + (240761673/400000000 : ℝ)*x 1 + (-412454537/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3046194229/10000000000 : ℝ)^39 ≤ (14009213723/62500000000 : ℝ)^31 := by
    have hnat : (3046194229 : ℕ)^39*62500000000^31 ≤ 14009213723^31*10000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3046194229 10000000000 14009213723 62500000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (240761673/400000000 : ℝ)^39 ≤ (52799668553677/100000000000000 : ℝ)^31 := by
    have hnat : (240761673 : ℕ)^39*100000000000000^31 ≤ 52799668553677^31*400000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      240761673 400000000 52799668553677 100000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (412454537/1250000000 : ℝ)^39 ≤ (6196397367917/25000000000000 : ℝ)^31 := by
    have hnat : (412454537 : ℕ)^39*25000000000000^31 ≤ 6196397367917^31*1250000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      412454537 1250000000 6196397367917 25000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (39/8 : ℝ)) 39 31 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3046194229/10000000000 : ℝ), (240761673/400000000 : ℝ), (-412454537/1250000000 : ℝ)] ![(14009213723/62500000000 : ℝ), (52799668553677/100000000000000 : ℝ), (6196397367917/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3046194229/10000000000 : ℝ)|^39 ≤ (14009213723/62500000000 : ℝ)^31
        have hw : |(3046194229/10000000000 : ℝ)|=(3046194229/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(240761673/400000000 : ℝ)|^39 ≤ (52799668553677/100000000000000 : ℝ)^31
        have hw : |(240761673/400000000 : ℝ)|=(240761673/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-412454537/1250000000 : ℝ)|^39 ≤ (6196397367917/25000000000000 : ℝ)^31
        have hw : |(-412454537/1250000000 : ℝ)|=(412454537/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c317080_s1_s1_12 (p : ℝ) (hpa : (77/16 : ℝ) ≤ p) (hpb : p ≤ (39/8 : ℝ)) (x : Fin 3 → ℝ) :
    (3917848957/10000000000 : ℝ)*x 0 + (980168043/2000000000 : ℝ)*x 1 + (1841801517/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3917848957/10000000000 : ℝ)^39 ≤ (7690733213613/25000000000000 : ℝ)^31 := by
    have hnat : (3917848957 : ℕ)^39*25000000000000^31 ≤ 7690733213613^31*10000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3917848957 10000000000 7690733213613 25000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (980168043/2000000000 : ℝ)^39 ≤ (20384983540017/50000000000000 : ℝ)^31 := by
    have hnat : (980168043 : ℕ)^39*50000000000000^31 ≤ 20384983540017^31*2000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      980168043 2000000000 20384983540017 50000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1841801517/5000000000 : ℝ)^39 ≤ (28467100047463/100000000000000 : ℝ)^31 := by
    have hnat : (1841801517 : ℕ)^39*100000000000000^31 ≤ 28467100047463^31*5000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1841801517 5000000000 28467100047463 100000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (39/8 : ℝ)) 39 31 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3917848957/10000000000 : ℝ), (980168043/2000000000 : ℝ), (1841801517/5000000000 : ℝ)] ![(7690733213613/25000000000000 : ℝ), (20384983540017/50000000000000 : ℝ), (28467100047463/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3917848957/10000000000 : ℝ)|^39 ≤ (7690733213613/25000000000000 : ℝ)^31
        have hw : |(3917848957/10000000000 : ℝ)|=(3917848957/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(980168043/2000000000 : ℝ)|^39 ≤ (20384983540017/50000000000000 : ℝ)^31
        have hw : |(980168043/2000000000 : ℝ)|=(980168043/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1841801517/5000000000 : ℝ)|^39 ≤ (28467100047463/100000000000000 : ℝ)^31
        have hw : |(1841801517/5000000000 : ℝ)|=(1841801517/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c317080_s1_s1_13 (p : ℝ) (hpa : (77/16 : ℝ) ≤ p) (hpb : p ≤ (39/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-3362855993/10000000000 : ℝ)*x 0 + (5430709701/10000000000 : ℝ)*x 1 + (1829321551/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3362855993/10000000000 : ℝ)^39 ≤ (3173061442079/12500000000000 : ℝ)^31 := by
    have hnat : (3362855993 : ℕ)^39*12500000000000^31 ≤ 3173061442079^31*10000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3362855993 10000000000 3173061442079 12500000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5430709701/10000000000 : ℝ)^39 ≤ (11597716556527/25000000000000 : ℝ)^31 := by
    have hnat : (5430709701 : ℕ)^39*25000000000000^31 ≤ 11597716556527^31*10000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5430709701 10000000000 11597716556527 25000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1829321551/5000000000 : ℝ)^39 ≤ (28224642224747/100000000000000 : ℝ)^31 := by
    have hnat : (1829321551 : ℕ)^39*100000000000000^31 ≤ 28224642224747^31*5000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1829321551 5000000000 28224642224747 100000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (39/8 : ℝ)) 39 31 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-3362855993/10000000000 : ℝ), (5430709701/10000000000 : ℝ), (1829321551/5000000000 : ℝ)] ![(3173061442079/12500000000000 : ℝ), (11597716556527/25000000000000 : ℝ), (28224642224747/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-3362855993/10000000000 : ℝ)|^39 ≤ (3173061442079/12500000000000 : ℝ)^31
        have hw : |(-3362855993/10000000000 : ℝ)|=(3362855993/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5430709701/10000000000 : ℝ)|^39 ≤ (11597716556527/25000000000000 : ℝ)^31
        have hw : |(5430709701/10000000000 : ℝ)|=(5430709701/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1829321551/5000000000 : ℝ)|^39 ≤ (28224642224747/100000000000000 : ℝ)^31
        have hw : |(1829321551/5000000000 : ℝ)|=(1829321551/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c317080_s1_s1_14 (p : ℝ) (hpa : (77/16 : ℝ) ≤ p) (hpb : p ≤ (39/8 : ℝ)) (x : Fin 3 → ℝ) :
    (584606921/1000000000 : ℝ)*x 0 + (-134148613/2000000000 : ℝ)*x 1 + (1343032887/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (584606921/1000000000 : ℝ)^39 ≤ (50897893805609/100000000000000 : ℝ)^31 := by
    have hnat : (584606921 : ℕ)^39*100000000000000^31 ≤ 50897893805609^31*1000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      584606921 1000000000 50897893805609 100000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (134148613/2000000000 : ℝ)^39 ≤ (667977721387/20000000000000 : ℝ)^31 := by
    have hnat : (134148613 : ℕ)^39*20000000000000^31 ≤ 667977721387^31*2000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      134148613 2000000000 667977721387 20000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1343032887/2500000000 : ℝ)^39 ≤ (45762217578283/100000000000000 : ℝ)^31 := by
    have hnat : (1343032887 : ℕ)^39*100000000000000^31 ≤ 45762217578283^31*2500000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1343032887 2500000000 45762217578283 100000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (39/8 : ℝ)) 39 31 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(584606921/1000000000 : ℝ), (-134148613/2000000000 : ℝ), (1343032887/2500000000 : ℝ)] ![(50897893805609/100000000000000 : ℝ), (667977721387/20000000000000 : ℝ), (45762217578283/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(584606921/1000000000 : ℝ)|^39 ≤ (50897893805609/100000000000000 : ℝ)^31
        have hw : |(584606921/1000000000 : ℝ)|=(584606921/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-134148613/2000000000 : ℝ)|^39 ≤ (667977721387/20000000000000 : ℝ)^31
        have hw : |(-134148613/2000000000 : ℝ)|=(134148613/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1343032887/2500000000 : ℝ)|^39 ≤ (45762217578283/100000000000000 : ℝ)^31
        have hw : |(1343032887/2500000000 : ℝ)|=(1343032887/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c317080_s1_s1_15 (p : ℝ) (hpa : (77/16 : ℝ) ≤ p) (hpb : p ≤ (39/8 : ℝ)) (x : Fin 3 → ℝ) :
    (3104901717/10000000000 : ℝ)*x 0 + (2932555573/5000000000 : ℝ)*x 1 + (-855145531/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3104901717/10000000000 : ℝ)^39 ≤ (22959553270813/100000000000000 : ℝ)^31 := by
    have hnat : (3104901717 : ℕ)^39*100000000000000^31 ≤ 22959553270813^31*10000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3104901717 10000000000 22959553270813 100000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2932555573/5000000000 : ℝ)^39 ≤ (12776637612173/25000000000000 : ℝ)^31 := by
    have hnat : (2932555573 : ℕ)^39*25000000000000^31 ≤ 12776637612173^31*5000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2932555573 5000000000 12776637612173 25000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (855145531/2500000000 : ℝ)^39 ≤ (3241737032931/12500000000000 : ℝ)^31 := by
    have hnat : (855145531 : ℕ)^39*12500000000000^31 ≤ 3241737032931^31*2500000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      855145531 2500000000 3241737032931 12500000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (39/8 : ℝ)) 39 31 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3104901717/10000000000 : ℝ), (2932555573/5000000000 : ℝ), (-855145531/2500000000 : ℝ)] ![(22959553270813/100000000000000 : ℝ), (12776637612173/25000000000000 : ℝ), (3241737032931/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3104901717/10000000000 : ℝ)|^39 ≤ (22959553270813/100000000000000 : ℝ)^31
        have hw : |(3104901717/10000000000 : ℝ)|=(3104901717/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2932555573/5000000000 : ℝ)|^39 ≤ (12776637612173/25000000000000 : ℝ)^31
        have hw : |(2932555573/5000000000 : ℝ)|=(2932555573/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-855145531/2500000000 : ℝ)|^39 ≤ (3241737032931/12500000000000 : ℝ)^31
        have hw : |(-855145531/2500000000 : ℝ)|=(855145531/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c317080_s1_s1_19 (p : ℝ) (hpa : (77/16 : ℝ) ≤ p) (hpb : p ≤ (39/8 : ℝ)) (x : Fin 3 → ℝ) :
    (62350559/156250000 : ℝ)*x 0 + (4878856779/10000000000 : ℝ)*x 1 + (726647623/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (62350559/156250000 : ℝ)^39 ≤ (7870418706837/25000000000000 : ℝ)^31 := by
    have hnat : (62350559 : ℕ)^39*25000000000000^31 ≤ 7870418706837^31*156250000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      62350559 156250000 7870418706837 25000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4878856779/10000000000 : ℝ)^39 ≤ (40540025990309/100000000000000 : ℝ)^31 := by
    have hnat : (4878856779 : ℕ)^39*100000000000000^31 ≤ 40540025990309^31*10000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4878856779 10000000000 40540025990309 100000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (726647623/2000000000 : ℝ)^39 ≤ (5595659833629/20000000000000 : ℝ)^31 := by
    have hnat : (726647623 : ℕ)^39*20000000000000^31 ≤ 5595659833629^31*2000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      726647623 2000000000 5595659833629 20000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (39/8 : ℝ)) 39 31 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(62350559/156250000 : ℝ), (4878856779/10000000000 : ℝ), (726647623/2000000000 : ℝ)] ![(7870418706837/25000000000000 : ℝ), (40540025990309/100000000000000 : ℝ), (5595659833629/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(62350559/156250000 : ℝ)|^39 ≤ (7870418706837/25000000000000 : ℝ)^31
        have hw : |(62350559/156250000 : ℝ)|=(62350559/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4878856779/10000000000 : ℝ)|^39 ≤ (40540025990309/100000000000000 : ℝ)^31
        have hw : |(4878856779/10000000000 : ℝ)|=(4878856779/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(726647623/2000000000 : ℝ)|^39 ≤ (5595659833629/20000000000000 : ℝ)^31
        have hw : |(726647623/2000000000 : ℝ)|=(726647623/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c317080_s1_s1_20 (p : ℝ) (hpa : (77/16 : ℝ) ≤ p) (hpb : p ≤ (39/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-32584253/100000000 : ℝ)*x 0 + (170967807/312500000 : ℝ)*x 1 + (3715676669/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (32584253/100000000 : ℝ)^39 ≤ (4879354256661/20000000000000 : ℝ)^31 := by
    have hnat : (32584253 : ℕ)^39*20000000000000^31 ≤ 4879354256661^31*100000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      32584253 100000000 4879354256661 20000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (170967807/312500000 : ℝ)^39 ≤ (46823946477651/100000000000000 : ℝ)^31 := by
    have hnat : (170967807 : ℕ)^39*100000000000000^31 ≤ 46823946477651^31*312500000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      170967807 312500000 46823946477651 100000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3715676669/10000000000 : ℝ)^39 ≤ (5755856445997/20000000000000 : ℝ)^31 := by
    have hnat : (3715676669 : ℕ)^39*20000000000000^31 ≤ 5755856445997^31*10000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3715676669 10000000000 5755856445997 20000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (39/8 : ℝ)) 39 31 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-32584253/100000000 : ℝ), (170967807/312500000 : ℝ), (3715676669/10000000000 : ℝ)] ![(4879354256661/20000000000000 : ℝ), (46823946477651/100000000000000 : ℝ), (5755856445997/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-32584253/100000000 : ℝ)|^39 ≤ (4879354256661/20000000000000 : ℝ)^31
        have hw : |(-32584253/100000000 : ℝ)|=(32584253/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(170967807/312500000 : ℝ)|^39 ≤ (46823946477651/100000000000000 : ℝ)^31
        have hw : |(170967807/312500000 : ℝ)|=(170967807/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3715676669/10000000000 : ℝ)|^39 ≤ (5755856445997/20000000000000 : ℝ)^31
        have hw : |(3715676669/10000000000 : ℝ)|=(3715676669/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c317080_s1_s1_21 (p : ℝ) (hpa : (77/16 : ℝ) ≤ p) (hpb : p ≤ (39/8 : ℝ)) (x : Fin 3 → ℝ) :
    (6022265257/10000000000 : ℝ)*x 0 + (-275970183/5000000000 : ℝ)*x 1 + (42070611/80000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6022265257/10000000000 : ℝ)^39 ≤ (52835244402163/100000000000000 : ℝ)^31 := by
    have hnat : (6022265257 : ℕ)^39*100000000000000^31 ≤ 52835244402163^31*10000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6022265257 10000000000 52835244402163 100000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (275970183/5000000000 : ℝ)^39 ≤ (1306739953649/50000000000000 : ℝ)^31 := by
    have hnat : (275970183 : ℕ)^39*50000000000000^31 ≤ 1306739953649^31*5000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      275970183 5000000000 1306739953649 50000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (42070611/80000000 : ℝ)^39 ≤ (8910255133579/20000000000000 : ℝ)^31 := by
    have hnat : (42070611 : ℕ)^39*20000000000000^31 ≤ 8910255133579^31*80000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      42070611 80000000 8910255133579 20000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (39/8 : ℝ)) 39 31 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6022265257/10000000000 : ℝ), (-275970183/5000000000 : ℝ), (42070611/80000000 : ℝ)] ![(52835244402163/100000000000000 : ℝ), (1306739953649/50000000000000 : ℝ), (8910255133579/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6022265257/10000000000 : ℝ)|^39 ≤ (52835244402163/100000000000000 : ℝ)^31
        have hw : |(6022265257/10000000000 : ℝ)|=(6022265257/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-275970183/5000000000 : ℝ)|^39 ≤ (1306739953649/50000000000000 : ℝ)^31
        have hw : |(-275970183/5000000000 : ℝ)|=(275970183/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(42070611/80000000 : ℝ)|^39 ≤ (8910255133579/20000000000000 : ℝ)^31
        have hw : |(42070611/80000000 : ℝ)|=(42070611/80000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c317080_s1_s1_22 (p : ℝ) (hpa : (77/16 : ℝ) ≤ p) (hpb : p ≤ (39/8 : ℝ)) (x : Fin 3 → ℝ) :
    (23853937/80000000 : ℝ)*x 0 + (1197302801/2000000000 : ℝ)*x 1 + (-1700083419/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (23853937/80000000 : ℝ)^39 ≤ (10909867119533/50000000000000 : ℝ)^31 := by
    have hnat : (23853937 : ℕ)^39*50000000000000^31 ≤ 10909867119533^31*80000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      23853937 80000000 10909867119533 50000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1197302801/2000000000 : ℝ)^39 ≤ (6555118283631/12500000000000 : ℝ)^31 := by
    have hnat : (1197302801 : ℕ)^39*12500000000000^31 ≤ 6555118283631^31*2000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1197302801 2000000000 6555118283631 12500000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1700083419/5000000000 : ℝ)^39 ≤ (12869659733309/50000000000000 : ℝ)^31 := by
    have hnat : (1700083419 : ℕ)^39*50000000000000^31 ≤ 12869659733309^31*5000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1700083419 5000000000 12869659733309 50000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (39/8 : ℝ)) 39 31 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(23853937/80000000 : ℝ), (1197302801/2000000000 : ℝ), (-1700083419/5000000000 : ℝ)] ![(10909867119533/50000000000000 : ℝ), (6555118283631/12500000000000 : ℝ), (12869659733309/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(23853937/80000000 : ℝ)|^39 ≤ (10909867119533/50000000000000 : ℝ)^31
        have hw : |(23853937/80000000 : ℝ)|=(23853937/80000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1197302801/2000000000 : ℝ)|^39 ≤ (6555118283631/12500000000000 : ℝ)^31
        have hw : |(1197302801/2000000000 : ℝ)|=(1197302801/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1700083419/5000000000 : ℝ)|^39 ≤ (12869659733309/50000000000000 : ℝ)^31
        have hw : |(-1700083419/5000000000 : ℝ)|=(1700083419/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c317080_s1_s1_25 (p : ℝ) (hpa : (77/16 : ℝ) ≤ p) (hpb : p ≤ (39/8 : ℝ)) (x : Fin 3 → ℝ) :
    (4123919097/10000000000 : ℝ)*x 0 + (2390522123/5000000000 : ℝ)*x 1 + (900283099/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4123919097/10000000000 : ℝ)^39 ≤ (16406099366929/50000000000000 : ℝ)^31 := by
    have hnat : (4123919097 : ℕ)^39*50000000000000^31 ≤ 16406099366929^31*10000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4123919097 10000000000 16406099366929 50000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2390522123/5000000000 : ℝ)^39 ≤ (3952018416549/10000000000000 : ℝ)^31 := by
    have hnat : (2390522123 : ℕ)^39*10000000000000^31 ≤ 3952018416549^31*5000000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2390522123 5000000000 3952018416549 10000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (900283099/2500000000 : ℝ)^39 ≤ (13833808544707/50000000000000 : ℝ)^31 := by
    have hnat : (900283099 : ℕ)^39*50000000000000^31 ≤ 13833808544707^31*2500000000^39 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      900283099 2500000000 13833808544707 50000000000000 39 31 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (39/8 : ℝ)) 39 31 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4123919097/10000000000 : ℝ), (2390522123/5000000000 : ℝ), (900283099/2500000000 : ℝ)] ![(16406099366929/50000000000000 : ℝ), (3952018416549/10000000000000 : ℝ), (13833808544707/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4123919097/10000000000 : ℝ)|^39 ≤ (16406099366929/50000000000000 : ℝ)^31
        have hw : |(4123919097/10000000000 : ℝ)|=(4123919097/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2390522123/5000000000 : ℝ)|^39 ≤ (3952018416549/10000000000000 : ℝ)^31
        have hw : |(2390522123/5000000000 : ℝ)|=(2390522123/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(900283099/2500000000 : ℝ)|^39 ≤ (13833808544707/50000000000000 : ℝ)^31
        have hw : |(900283099/2500000000 : ℝ)|=(900283099/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c317080_s1 (p : ℝ) (hpa : (77/16 : ℝ) ≤ p) (hpb : p ≤ (39/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (89931/50000 : ℝ) (34473/20000 : ℝ) (19897/25000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, false], ![true, true, true]])
    (hprev0 : (0 : ℝ) ≤ ((2203/3125 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(2203/3125 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((42059/100000 : ℝ)*X 0 1+(1 : ℝ)*X 0 2+(42059/100000 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(75911/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(75911/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((16777/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(16777/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((9/6250 : ℝ)*X 0 1+(1 : ℝ)*X 0 2+(9/6250 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(4891/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(4891/25000 : ℝ)*X 1 2) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (19897/25000 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (19897/25000 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (19897/25000 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (19897/25000 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((-1 : ℝ)*(X 0 0+X 2 0)) ∧ ((-1 : ℝ)*(X 0 0+X 2 0)) ≤ ((-1 : ℝ)*(X 0 2+X 2 2)) ∧ ((-1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((-1 : ℝ)*pair X 1 0) ∧ ((-1 : ℝ)*pair X 1 0) ≤ ((-1 : ℝ)*pair X 1 2) ∧ ((-1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (19897/25000 : ℝ)*P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (19897/25000 : ℝ)*P 2 ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((1 : ℝ)*(X 0 1+X 1 1)) ∧ ((1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((1 : ℝ)*pair X 2 1) ∧ ((1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base49 : ((1 : ℝ)*X 0 0+(1 : ℝ)*X 2 0) ≤ (0 : ℝ) := by
    linarith only [order1.1]
  have base50 : ((-1 : ℝ)*X 0 0+(1 : ℝ)*X 0 2+(-1 : ℝ)*X 2 0+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.2.1]
  have base60 : ((-1 : ℝ)*X 0 0+(1 : ℝ)*X 0 1+(-1 : ℝ)*X 1 0+(1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
    linarith only [order2.2.1]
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
  rcases hprev0 with ⟨ratio_s0_0,ratio_s0_1,ratio_s0_2⟩
  have s1_pow0 : (2203/3125 : ℝ) ^ (77/16 : ℝ) ≤ (2323815002692633697/12500000000000000000 : ℝ) := by
    have hpowers : (2203/3125 : ℝ)^77 ≤ (2323815002692633697/12500000000000000000 : ℝ)^16 := by
      have hnat : (2203 : ℕ)^77*12500000000000000000^16 ≤ 2323815002692633697^16*3125^77 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2203 3125 2323815002692633697 12500000000000000000 77 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2203/3125 : ℝ)) (X := (2323815002692633697/12500000000000000000 : ℝ)) (by norm_num) (by norm_num) 77 16 (by norm_num) hpowers
    exact h
  have s1_corner0a : (14823815002692633697/12500000000000000000 : ℝ) ≤ (10360650112386377/10000000000000000 : ℝ) ^ (77/16 : ℝ) := by
    have hpowers : (14823815002692633697/12500000000000000000 : ℝ)^16 ≤ (10360650112386377/10000000000000000 : ℝ)^77 := by
      have hnat : (14823815002692633697 : ℕ)^16*10000000000000000^77 ≤ 10360650112386377^77*12500000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        14823815002692633697 12500000000000000000 10360650112386377 10000000000000000 16 77 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10360650112386377/10000000000000000 : ℝ)) (X := (14823815002692633697/12500000000000000000 : ℝ)) (by norm_num) 77 16 (by norm_num) hpowers
    exact h
  have s1_corner0b : (8573815002692633697/6250000000000000000 : ℝ) ≤ (10678952193737343/10000000000000000 : ℝ) ^ (77/16 : ℝ) := by
    have hpowers : (8573815002692633697/6250000000000000000 : ℝ)^16 ≤ (10678952193737343/10000000000000000 : ℝ)^77 := by
      have hnat : (8573815002692633697 : ℕ)^16*10000000000000000^77 ≤ 10678952193737343^77*6250000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        8573815002692633697 6250000000000000000 10678952193737343 10000000000000000 16 77 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10678952193737343/10000000000000000 : ℝ)) (X := (8573815002692633697/6250000000000000000 : ℝ)) (by norm_num) 77 16 (by norm_num) hpowers
    exact h
  have major_s1_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(360650112386377/7049600000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(159151040675483/3524800000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (77/16 : ℝ)) (rho := (2203/3125 : ℝ)) (alpha := (360650112386377/7049600000000000 : ℝ)) (beta := (159151040675483/3524800000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow0,s1_corner0a]) (by linarith only [s1_pow0,s1_corner0b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, false], ![true, true, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (2203/3125 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(360650112386377/7049600000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(159151040675483/3524800000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow1 : (42059/100000 : ℝ) ^ (77/16 : ℝ) ≤ (387044740351989511/25000000000000000000 : ℝ) := by
    have hpowers : (42059/100000 : ℝ)^77 ≤ (387044740351989511/25000000000000000000 : ℝ)^16 := by
      have hnat : (42059 : ℕ)^77*25000000000000000000^16 ≤ 387044740351989511^16*100000^77 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        42059 100000 387044740351989511 25000000000000000000 77 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (42059/100000 : ℝ)) (X := (387044740351989511/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 77 16 (by norm_num) hpowers
    exact h
  have s1_corner1a : (25387044740351989511/25000000000000000000 : ℝ) ≤ (1003197447863449/1000000000000000 : ℝ) ^ (77/16 : ℝ) := by
    have hpowers : (25387044740351989511/25000000000000000000 : ℝ)^16 ≤ (1003197447863449/1000000000000000 : ℝ)^77 := by
      have hnat : (25387044740351989511 : ℕ)^16*1000000000000000^77 ≤ 1003197447863449^77*25000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25387044740351989511 25000000000000000000 1003197447863449 1000000000000000 16 77 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1003197447863449/1000000000000000 : ℝ)) (X := (25387044740351989511/25000000000000000000 : ℝ)) (by norm_num) 77 16 (by norm_num) hpowers
    exact h
  have s1_corner1b : (12887044740351989511/12500000000000000000 : ℝ) ≤ (10063565077761509/10000000000000000 : ℝ) ^ (77/16 : ℝ) := by
    have hpowers : (12887044740351989511/12500000000000000000 : ℝ)^16 ≤ (10063565077761509/10000000000000000 : ℝ)^77 := by
      have hnat : (12887044740351989511 : ℕ)^16*10000000000000000^77 ≤ 10063565077761509^77*12500000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12887044740351989511 12500000000000000000 10063565077761509 10000000000000000 16 77 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10063565077761509/10000000000000000 : ℝ)) (X := (12887044740351989511/12500000000000000000 : ℝ)) (by norm_num) 77 16 (by norm_num) hpowers
    exact h
  have major_s1_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(3197447863449/420590000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2))+(31590599127019/4205900000000000 : ℝ)*((-1 : ℝ)*(X 0 0+X 2 0)) := by
    have hh := chart_majorant (a := (77/16 : ℝ)) (rho := (42059/100000 : ℝ)) (alpha := (3197447863449/420590000000000 : ℝ)) (beta := (31590599127019/4205900000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow1,s1_corner1a]) (by linarith only [s1_pow1,s1_corner1b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, false], ![true, true, true]] hX 1 (by
        change ((-1 : ℝ)*pair X 1 2) ≤ (42059/100000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(3197447863449/420590000000000 : ℝ)*((-1 : ℝ)*pair X 1 2)+(31590599127019/4205900000000000 : ℝ)*((-1 : ℝ)*pair X 1 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow2 : (75911/100000 : ℝ) ^ (77/16 : ℝ) ≤ (26544003699890988277/100000000000000000000 : ℝ) := by
    have hpowers : (75911/100000 : ℝ)^77 ≤ (26544003699890988277/100000000000000000000 : ℝ)^16 := by
      have hnat : (75911 : ℕ)^77*100000000000000000000^16 ≤ 26544003699890988277^16*100000^77 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        75911 100000 26544003699890988277 100000000000000000000 77 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (75911/100000 : ℝ)) (X := (26544003699890988277/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 77 16 (by norm_num) hpowers
    exact h
  have s1_corner2a : (126544003699890988277/100000000000000000000 : ℝ) ≤ (5250673408961089/5000000000000000 : ℝ) ^ (77/16 : ℝ) := by
    have hpowers : (126544003699890988277/100000000000000000000 : ℝ)^16 ≤ (5250673408961089/5000000000000000 : ℝ)^77 := by
      have hnat : (126544003699890988277 : ℕ)^16*5000000000000000^77 ≤ 5250673408961089^77*100000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        126544003699890988277 100000000000000000000 5250673408961089 5000000000000000 16 77 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5250673408961089/5000000000000000 : ℝ)) (X := (126544003699890988277/100000000000000000000 : ℝ)) (by norm_num) 77 16 (by norm_num) hpowers
    exact h
  have s1_corner2b : (76544003699890988277/50000000000000000000 : ℝ) ≤ (2731299610368401/2500000000000000 : ℝ) ^ (77/16 : ℝ) := by
    have hpowers : (76544003699890988277/50000000000000000000 : ℝ)^16 ≤ (2731299610368401/2500000000000000 : ℝ)^77 := by
      have hnat : (76544003699890988277 : ℕ)^16*2500000000000000^77 ≤ 2731299610368401^77*50000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        76544003699890988277 50000000000000000000 2731299610368401 2500000000000000 16 77 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2731299610368401/2500000000000000 : ℝ)) (X := (76544003699890988277/50000000000000000000 : ℝ)) (by norm_num) 77 16 (by norm_num) hpowers
    exact h
  have major_s1_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(250673408961089/3795550000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(211925811775713/3795550000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (77/16 : ℝ)) (rho := (75911/100000 : ℝ)) (alpha := (250673408961089/3795550000000000 : ℝ)) (beta := (211925811775713/3795550000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow2,s1_corner2a]) (by linarith only [s1_pow2,s1_corner2b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, false], ![true, true, true]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (75911/100000 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(250673408961089/3795550000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(211925811775713/3795550000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s1_0 : ((-837992357/2500000000 : ℝ)*X 0 0+(21722477/40000000 : ℝ)*X 0 1+(183469351/500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c317080_s1_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_1 : ((5851520963/10000000000 : ℝ)*X 1 0+(-134317361/2000000000 : ℝ)*X 1 1+(2683032353/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c317080_s1_s1_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_2 : ((1557444541/5000000000 : ℝ)*X 2 0+(5865960953/10000000000 : ℝ)*X 2 1+(-3409856149/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c317080_s1_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_7 : ((-3373762801/10000000000 : ℝ)*X 0 0+(5424845549/10000000000 : ℝ)*X 0 1+(730891687/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c317080_s1_s1_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_8 : ((91034631/156250000 : ℝ)*X 1 0+(-103882431/2000000000 : ℝ)*X 1 1+(5477870277/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c317080_s1_s1_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_9 : ((3046194229/10000000000 : ℝ)*X 2 0+(240761673/400000000 : ℝ)*X 2 1+(-412454537/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c317080_s1_s1_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_12 : ((3917848957/10000000000 : ℝ)*X 0 0+(980168043/2000000000 : ℝ)*X 0 1+(1841801517/5000000000 : ℝ)*X 0 2+(3917848957/10000000000 : ℝ)*X 1 0+(980168043/2000000000 : ℝ)*X 1 1+(1841801517/5000000000 : ℝ)*X 1 2+(3917848957/10000000000 : ℝ)*X 2 0+(980168043/2000000000 : ℝ)*X 2 1+(1841801517/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c317080_s1_s1_12 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_13 : ((-3362855993/10000000000 : ℝ)*X 0 0+(5430709701/10000000000 : ℝ)*X 0 1+(1829321551/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c317080_s1_s1_13 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_14 : ((584606921/1000000000 : ℝ)*X 1 0+(-134148613/2000000000 : ℝ)*X 1 1+(1343032887/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c317080_s1_s1_14 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_15 : ((3104901717/10000000000 : ℝ)*X 2 0+(2932555573/5000000000 : ℝ)*X 2 1+(-855145531/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c317080_s1_s1_15 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_19 : ((62350559/156250000 : ℝ)*X 0 0+(4878856779/10000000000 : ℝ)*X 0 1+(726647623/2000000000 : ℝ)*X 0 2+(62350559/156250000 : ℝ)*X 1 0+(4878856779/10000000000 : ℝ)*X 1 1+(726647623/2000000000 : ℝ)*X 1 2+(62350559/156250000 : ℝ)*X 2 0+(4878856779/10000000000 : ℝ)*X 2 1+(726647623/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c317080_s1_s1_19 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_20 : ((-32584253/100000000 : ℝ)*X 0 0+(170967807/312500000 : ℝ)*X 0 1+(3715676669/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c317080_s1_s1_20 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_21 : ((6022265257/10000000000 : ℝ)*X 1 0+(-275970183/5000000000 : ℝ)*X 1 1+(42070611/80000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c317080_s1_s1_21 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_22 : ((23853937/80000000 : ℝ)*X 2 0+(1197302801/2000000000 : ℝ)*X 2 1+(-1700083419/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c317080_s1_s1_22 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_25 : ((4123919097/10000000000 : ℝ)*X 0 0+(2390522123/5000000000 : ℝ)*X 0 1+(900283099/2500000000 : ℝ)*X 0 2+(4123919097/10000000000 : ℝ)*X 1 0+(2390522123/5000000000 : ℝ)*X 1 1+(900283099/2500000000 : ℝ)*X 1 2+(4123919097/10000000000 : ℝ)*X 2 0+(2390522123/5000000000 : ℝ)*X 2 1+(900283099/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c317080_s1_s1_25 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s1_0 : (0 : ℝ) ≤ ((16777/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(16777/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (102187920893296295754638967/14512457950000000000000000000000 : ℝ) := by norm_num
    linear_combination (1199148710951/1000000000000 : ℝ)*(base40) + (14286156493193/1000000000000 : ℝ)*(base49) + (631669156503/100000000000 : ℝ)*(base50) + (546533/1000000000000 : ℝ)*(base60) + (6076413877677/250000000000 : ℝ)*(major_s1_0) + (6076413877677/250000000000 : ℝ)*(major_s1_1) + (6076413877677/250000000000 : ℝ)*(major_s1_2) + (660357697/1000000000000 : ℝ)*(sp_s1_2) + (35097806372121/1000000000000 : ℝ)*(sp_s1_7) + (35096850393349/1000000000000 : ℝ)*(sp_s1_8) + (35096551591547/1000000000000 : ℝ)*(sp_s1_9) + (13513502302159/1000000000000 : ℝ)*(sp_s1_12) + (238994693/250000000000 : ℝ)*(sp_s1_14) + (594422877/1000000000000 : ℝ)*(sp_s1_22) + (13513502302159/1000000000000 : ℝ)*(f.failure) + (35097806372121/1000000000000 : ℝ)*(f.sum) + (246500504415626159/453514310937500000000000000000 : ℝ)*base62 + (49709986098953/172525000000000000000000000 : ℝ)*base64 + (26493717055311/420590000000000000000000000 : ℝ)*base66 + (299992772066903/345050000000000000000000000 : ℝ)*base68 + (3532521908744772601/12162322400000000000000000000000 : ℝ)*base71 + (688755721443209/881200000000000000000000000 : ℝ)*base72 + (1159526227130201/2102950000000000000000000000 : ℝ)*base74 + (626107985950411/1762400000000000000000000000 : ℝ)*base76 + (446121222155203229/37062390800000000000000000000000 : ℝ)*base79 + (61029/50000000000000000 : ℝ)*base87 + (61029/50000000000000000 : ℝ)*base89 + (61029/50000000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s1_1 : (0 : ℝ) ≤ ((9/6250 : ℝ)*X 0 1+(1 : ℝ)*X 0 2+(9/6250 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (54566976894025121709127557/4632798850000000000000000000000 : ℝ) := by norm_num
    linear_combination (257196875093/1000000000000 : ℝ)*(base40) + (245936374969/200000000000 : ℝ)*(base49) + (1037923/500000000000 : ℝ)*(base60) + (119238456891/31250000000 : ℝ)*(major_s1_0) + (119238456891/31250000000 : ℝ)*(major_s1_1) + (119238456891/31250000000 : ℝ)*(major_s1_2) + (1527642037/125000000000 : ℝ)*(sp_s1_0) + (164121389/500000000000 : ℝ)*(sp_s1_1) + (6299647873/500000000000 : ℝ)*(sp_s1_7) + (5485015670739/1000000000000 : ℝ)*(sp_s1_13) + (275463184753/50000000000 : ℝ)*(sp_s1_14) + (5509836102781/1000000000000 : ℝ)*(sp_s1_15) + (2121421212103/1000000000000 : ℝ)*(sp_s1_19) + (244164943/1000000000000 : ℝ)*(sp_s1_21) + (2121421212103/1000000000000 : ℝ)*(f.failure) + (5509836102781/1000000000000 : ℝ)*(f.sum) + (19374639468936472493/159637037450000000000000000000000 : ℝ)*base63 + (1554753108245297/1897775000000000000000000000 : ℝ)*base64 + (55148437283483/84118000000000000000000000 : ℝ)*base66 + (2855692274741047/3795550000000000000000000000 : ℝ)*base68 + (363531272957790043/16723193300000000000000000000000 : ℝ)*base71 + (99506453048917/110150000000000000000000000 : ℝ)*base72 + (1308339515168839/2102950000000000000000000000 : ℝ)*base74 + (143883894409983/220300000000000000000000000 : ℝ)*base76 + (135672585558963689/2316399425000000000000000000000 : ℝ)*base78 + (34893/50000000000000000 : ℝ)*base87 + (34893/50000000000000000 : ℝ)*base89 + (34893/50000000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s1_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(4891/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(4891/25000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (891280136295523722171445671/74124781600000000000000000000000 : ℝ) := by norm_num
    linear_combination (601892340757/250000000000 : ℝ)*(base40) + (3540923751249/200000000000 : ℝ)*(base49) + (7582891311109/1000000000000 : ℝ)*(base50) + (15214382396387/500000000000 : ℝ)*(major_s1_0) + (15214382396387/500000000000 : ℝ)*(major_s1_1) + (15214382396387/500000000000 : ℝ)*(major_s1_2) + (228475853/200000000000 : ℝ)*(sp_s1_1) + (276272211/200000000000 : ℝ)*(sp_s1_2) + (1327180653/1000000000000 : ℝ)*(sp_s1_9) + (15831789/100000000000 : ℝ)*(sp_s1_19) + (2196984295223/50000000000 : ℝ)*(sp_s1_20) + (8787708705039/200000000000 : ℝ)*(sp_s1_21) + (686515271293/15625000000 : ℝ)*(sp_s1_22) + (8458840677589/500000000000 : ℝ)*(sp_s1_25) + (4229459918267/250000000000 : ℝ)*(f.failure) + (2196984295223/50000000000 : ℝ)*(f.sum) + (13454045207469364721/159637037450000000000000000000000 : ℝ)*base63 + (4779861632233/237221875000000000000000000 : ℝ)*base64 + (26988532170157/105147500000000000000000000 : ℝ)*base66 + (95134864153997/1897775000000000000000000000 : ℝ)*base68 + (48815270647375832701/267571092800000000000000000000000 : ℝ)*base71 + (173490741780799/1762400000000000000000000000 : ℝ)*base72 + (18484449432061/262868750000000000000000000 : ℝ)*base74 + (64159335444859/3524800000000000000000000000 : ℝ)*base77 + (9727749304313095541/74124781600000000000000000000000 : ℝ)*base78 + (5423/12500000000000000 : ℝ)*base86 + (5423/12500000000000000 : ℝ)*base88 + (5423/12500000000000000 : ℝ)*base90 + hcertificate_margin
  exact ⟨ratio_s1_0,ratio_s1_1,ratio_s1_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (77/16 : ℝ) ≤ p) (hpb : p ≤ (39/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (89931/50000 : ℝ) (34473/20000 : ℝ) (19897/25000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, false], ![true, true, true]])
    (hprev0 : (0 : ℝ) ≤ ((2203/3125 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(2203/3125 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((42059/100000 : ℝ)*X 0 1+(1 : ℝ)*X 0 2+(42059/100000 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(75911/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(75911/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((16777/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(16777/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((9/6250 : ℝ)*X 0 1+(1 : ℝ)*X 0 2+(9/6250 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(4891/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(4891/25000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c317080_s1 p hpa hpb X hX hprev0

#print axioms solution

-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_w1029_box
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T13:37:15.709425+00:00
-- url     : https://prove2.me/submissions/c84a2725-d25b-488f-82ce-f1ab44d62a9f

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
theorem support_rectangle_w1029_box_0 (p : ℝ) (hpa : (8221/2048 : ℝ) ≤ p) (hpb : p ≤ (4111/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-418272541/2000000000 : ℝ)*x 0 + (2688931551/5000000000 : ℝ)*x 1 + (1344465711/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (418272541/2000000000 : ℝ)^4111 ≤ (1244533265693/10000000000000 : ℝ)^3087 := by
    have hnat : (418272541 : ℕ)^4111*10000000000000^3087 ≤ 1244533265693^3087*2000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      418272541 2000000000 1244533265693 10000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2688931551/5000000000 : ℝ)^4111 ≤ (43777335064009/100000000000000 : ℝ)^3087 := by
    have hnat : (2688931551 : ℕ)^4111*100000000000000^3087 ≤ 43777335064009^3087*5000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2688931551 5000000000 43777335064009 100000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1344465711/2500000000 : ℝ)^4111 ≤ (43777332267153/100000000000000 : ℝ)^3087 := by
    have hnat : (1344465711 : ℕ)^4111*100000000000000^3087 ≤ 43777332267153^3087*2500000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1344465711 2500000000 43777332267153 100000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4111/1024 : ℝ)) 4111 3087 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-418272541/2000000000 : ℝ), (2688931551/5000000000 : ℝ), (1344465711/2500000000 : ℝ)] ![(1244533265693/10000000000000 : ℝ), (43777335064009/100000000000000 : ℝ), (43777332267153/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-418272541/2000000000 : ℝ)|^4111 ≤ (1244533265693/10000000000000 : ℝ)^3087
        have hw : |(-418272541/2000000000 : ℝ)|=(418272541/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2688931551/5000000000 : ℝ)|^4111 ≤ (43777335064009/100000000000000 : ℝ)^3087
        have hw : |(2688931551/5000000000 : ℝ)|=(2688931551/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1344465711/2500000000 : ℝ)|^4111 ≤ (43777332267153/100000000000000 : ℝ)^3087
        have hw : |(1344465711/2500000000 : ℝ)|=(1344465711/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1029_box_1 (p : ℝ) (hpa : (8221/2048 : ℝ) ≤ p) (hpb : p ≤ (4111/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2647383419/5000000000 : ℝ)*x 0 + (-2203749693/10000000000 : ℝ)*x 1 + (5377863007/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2647383419/5000000000 : ℝ)^4111 ≤ (8575768848939/20000000000000 : ℝ)^3087 := by
    have hnat : (2647383419 : ℕ)^4111*20000000000000^3087 ≤ 8575768848939^3087*5000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2647383419 5000000000 8575768848939 20000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2203749693/10000000000 : ℝ)^4111 ≤ (1667977712129/12500000000000 : ℝ)^3087 := by
    have hnat : (2203749693 : ℕ)^4111*12500000000000^3087 ≤ 1667977712129^3087*10000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2203749693 10000000000 1667977712129 12500000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5377863007/10000000000 : ℝ)^4111 ≤ (43777334034159/100000000000000 : ℝ)^3087 := by
    have hnat : (5377863007 : ℕ)^4111*100000000000000^3087 ≤ 43777334034159^3087*10000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5377863007 10000000000 43777334034159 100000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4111/1024 : ℝ)) 4111 3087 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2647383419/5000000000 : ℝ), (-2203749693/10000000000 : ℝ), (5377863007/10000000000 : ℝ)] ![(8575768848939/20000000000000 : ℝ), (1667977712129/12500000000000 : ℝ), (43777334034159/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2647383419/5000000000 : ℝ)|^4111 ≤ (8575768848939/20000000000000 : ℝ)^3087
        have hw : |(2647383419/5000000000 : ℝ)|=(2647383419/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2203749693/10000000000 : ℝ)|^4111 ≤ (1667977712129/12500000000000 : ℝ)^3087
        have hw : |(-2203749693/10000000000 : ℝ)|=(2203749693/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5377863007/10000000000 : ℝ)|^4111 ≤ (43777334034159/100000000000000 : ℝ)^3087
        have hw : |(5377863007/10000000000 : ℝ)|=(5377863007/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1029_box_2 (p : ℝ) (hpa : (8221/2048 : ℝ) ≤ p) (hpb : p ≤ (4111/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5294766899/10000000000 : ℝ)*x 0 + (1075572593/2000000000 : ℝ)*x 1 + (-2203749669/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5294766899/10000000000 : ℝ)^4111 ≤ (42878844902561/100000000000000 : ℝ)^3087 := by
    have hnat : (5294766899 : ℕ)^4111*100000000000000^3087 ≤ 42878844902561^3087*10000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5294766899 10000000000 42878844902561 100000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1075572593/2000000000 : ℝ)^4111 ≤ (43777333578857/100000000000000 : ℝ)^3087 := by
    have hnat : (1075572593 : ℕ)^4111*100000000000000^3087 ≤ 43777333578857^3087*2000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1075572593 2000000000 43777333578857 100000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2203749669/10000000000 : ℝ)^4111 ≤ (6671910751753/50000000000000 : ℝ)^3087 := by
    have hnat : (2203749669 : ℕ)^4111*50000000000000^3087 ≤ 6671910751753^3087*10000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2203749669 10000000000 6671910751753 50000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4111/1024 : ℝ)) 4111 3087 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5294766899/10000000000 : ℝ), (1075572593/2000000000 : ℝ), (-2203749669/10000000000 : ℝ)] ![(42878844902561/100000000000000 : ℝ), (43777333578857/100000000000000 : ℝ), (6671910751753/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5294766899/10000000000 : ℝ)|^4111 ≤ (42878844902561/100000000000000 : ℝ)^3087
        have hw : |(5294766899/10000000000 : ℝ)|=(5294766899/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1075572593/2000000000 : ℝ)|^4111 ≤ (43777333578857/100000000000000 : ℝ)^3087
        have hw : |(1075572593/2000000000 : ℝ)|=(1075572593/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2203749669/10000000000 : ℝ)|^4111 ≤ (6671910751753/50000000000000 : ℝ)^3087
        have hw : |(-2203749669/10000000000 : ℝ)|=(2203749669/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1029_box_3 (p : ℝ) (hpa : (8221/2048 : ℝ) ≤ p) (hpb : p ≤ (4111/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (140301933/312500000 : ℝ)*x 0 + (2164310867/5000000000 : ℝ)*x 1 + (2164310831/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (140301933/312500000 : ℝ)^4111 ≤ (17211477606979/50000000000000 : ℝ)^3087 := by
    have hnat : (140301933 : ℕ)^4111*50000000000000^3087 ≤ 17211477606979^3087*312500000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      140301933 312500000 17211477606979 50000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2164310867/5000000000 : ℝ)^4111 ≤ (32788522750349/100000000000000 : ℝ)^3087 := by
    have hnat : (2164310867 : ℕ)^4111*100000000000000^3087 ≤ 32788522750349^3087*5000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2164310867 5000000000 32788522750349 100000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2164310831/5000000000 : ℝ)^4111 ≤ (655770440481/2000000000000 : ℝ)^3087 := by
    have hnat : (2164310831 : ℕ)^4111*2000000000000^3087 ≤ 655770440481^3087*5000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2164310831 5000000000 655770440481 2000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4111/1024 : ℝ)) 4111 3087 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(140301933/312500000 : ℝ), (2164310867/5000000000 : ℝ), (2164310831/5000000000 : ℝ)] ![(17211477606979/50000000000000 : ℝ), (32788522750349/100000000000000 : ℝ), (655770440481/2000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(140301933/312500000 : ℝ)|^4111 ≤ (17211477606979/50000000000000 : ℝ)^3087
        have hw : |(140301933/312500000 : ℝ)|=(140301933/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2164310867/5000000000 : ℝ)|^4111 ≤ (32788522750349/100000000000000 : ℝ)^3087
        have hw : |(2164310867/5000000000 : ℝ)|=(2164310867/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2164310831/5000000000 : ℝ)|^4111 ≤ (655770440481/2000000000000 : ℝ)^3087
        have hw : |(2164310831/5000000000 : ℝ)|=(2164310831/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1029_box_4 (p : ℝ) (hpa : (8221/2048 : ℝ) ≤ p) (hpb : p ≤ (4111/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-470853129/2000000000 : ℝ)*x 0 + (2639758773/5000000000 : ℝ)*x 1 + (5279517969/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (470853129/2000000000 : ℝ)^4111 ≤ (14571067042439/100000000000000 : ℝ)^3087 := by
    have hnat : (470853129 : ℕ)^4111*100000000000000^3087 ≤ 14571067042439^3087*2000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      470853129 2000000000 14571067042439 100000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2639758773/5000000000 : ℝ)^4111 ≤ (1334827005917/3125000000000 : ℝ)^3087 := by
    have hnat : (2639758773 : ℕ)^4111*3125000000000^3087 ≤ 1334827005917^3087*5000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2639758773 5000000000 1334827005917 3125000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5279517969/10000000000 : ℝ)^4111 ≤ (42714468746899/100000000000000 : ℝ)^3087 := by
    have hnat : (5279517969 : ℕ)^4111*100000000000000^3087 ≤ 42714468746899^3087*10000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5279517969 10000000000 42714468746899 100000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4111/1024 : ℝ)) 4111 3087 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-470853129/2000000000 : ℝ), (2639758773/5000000000 : ℝ), (5279517969/10000000000 : ℝ)] ![(14571067042439/100000000000000 : ℝ), (1334827005917/3125000000000 : ℝ), (42714468746899/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-470853129/2000000000 : ℝ)|^4111 ≤ (14571067042439/100000000000000 : ℝ)^3087
        have hw : |(-470853129/2000000000 : ℝ)|=(470853129/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2639758773/5000000000 : ℝ)|^4111 ≤ (1334827005917/3125000000000 : ℝ)^3087
        have hw : |(2639758773/5000000000 : ℝ)|=(2639758773/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5279517969/10000000000 : ℝ)|^4111 ≤ (42714468746899/100000000000000 : ℝ)^3087
        have hw : |(5279517969/10000000000 : ℝ)|=(5279517969/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1029_box_5 (p : ℝ) (hpa : (8221/2048 : ℝ) ≤ p) (hpb : p ≤ (4111/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5364427057/10000000000 : ℝ)*x 0 + (-1121040419/5000000000 : ℝ)*x 1 + (5279517297/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5364427057/10000000000 : ℝ)^4111 ≤ (43631741634621/100000000000000 : ℝ)^3087 := by
    have hnat : (5364427057 : ℕ)^4111*100000000000000^3087 ≤ 43631741634621^3087*10000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5364427057 10000000000 43631741634621 100000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1121040419/5000000000 : ℝ)^4111 ≤ (13653796840019/100000000000000 : ℝ)^3087 := by
    have hnat : (1121040419 : ℕ)^4111*100000000000000^3087 ≤ 13653796840019^3087*5000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1121040419 5000000000 13653796840019 100000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5279517297/10000000000 : ℝ)^4111 ≤ (42714461506527/100000000000000 : ℝ)^3087 := by
    have hnat : (5279517297 : ℕ)^4111*100000000000000^3087 ≤ 42714461506527^3087*10000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5279517297 10000000000 42714461506527 100000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4111/1024 : ℝ)) 4111 3087 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5364427057/10000000000 : ℝ), (-1121040419/5000000000 : ℝ), (5279517297/10000000000 : ℝ)] ![(43631741634621/100000000000000 : ℝ), (13653796840019/100000000000000 : ℝ), (42714461506527/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5364427057/10000000000 : ℝ)|^4111 ≤ (43631741634621/100000000000000 : ℝ)^3087
        have hw : |(5364427057/10000000000 : ℝ)|=(5364427057/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1121040419/5000000000 : ℝ)|^4111 ≤ (13653796840019/100000000000000 : ℝ)^3087
        have hw : |(-1121040419/5000000000 : ℝ)|=(1121040419/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5279517297/10000000000 : ℝ)|^4111 ≤ (42714461506527/100000000000000 : ℝ)^3087
        have hw : |(5279517297/10000000000 : ℝ)|=(5279517297/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1029_box_6 (p : ℝ) (hpa : (8221/2048 : ℝ) ≤ p) (hpb : p ≤ (4111/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5364426343/10000000000 : ℝ)*x 0 + (263975907/500000000 : ℝ)*x 1 + (-70065021/312500000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5364426343/10000000000 : ℝ)^4111 ≤ (5453966737613/12500000000000 : ℝ)^3087 := by
    have hnat : (5364426343 : ℕ)^4111*12500000000000^3087 ≤ 5453966737613^3087*10000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5364426343 10000000000 5453966737613 12500000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (263975907/500000000 : ℝ)^4111 ≤ (8542894117863/20000000000000 : ℝ)^3087 := by
    have hnat : (263975907 : ℕ)^4111*20000000000000^3087 ≤ 8542894117863^3087*500000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      263975907 500000000 8542894117863 20000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (70065021/312500000 : ℝ)^4111 ≤ (1706724436723/12500000000000 : ℝ)^3087 := by
    have hnat : (70065021 : ℕ)^4111*12500000000000^3087 ≤ 1706724436723^3087*312500000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      70065021 312500000 1706724436723 12500000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4111/1024 : ℝ)) 4111 3087 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5364426343/10000000000 : ℝ), (263975907/500000000 : ℝ), (-70065021/312500000 : ℝ)] ![(5453966737613/12500000000000 : ℝ), (8542894117863/20000000000000 : ℝ), (1706724436723/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5364426343/10000000000 : ℝ)|^4111 ≤ (5453966737613/12500000000000 : ℝ)^3087
        have hw : |(5364426343/10000000000 : ℝ)|=(5364426343/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(263975907/500000000 : ℝ)|^4111 ≤ (8542894117863/20000000000000 : ℝ)^3087
        have hw : |(263975907/500000000 : ℝ)|=(263975907/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-70065021/312500000 : ℝ)|^4111 ≤ (1706724436723/12500000000000 : ℝ)^3087
        have hw : |(-70065021/312500000 : ℝ)|=(70065021/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1029_box_7 (p : ℝ) (hpa : (8221/2048 : ℝ) ≤ p) (hpb : p ≤ (4111/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4271708571/10000000000 : ℝ)*x 0 + (443757631/1000000000 : ℝ)*x 1 + (4437576807/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4271708571/10000000000 : ℝ)^4111 ≤ (3221566751279/10000000000000 : ℝ)^3087 := by
    have hnat : (4271708571 : ℕ)^4111*10000000000000^3087 ≤ 3221566751279^3087*10000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4271708571 10000000000 3221566751279 10000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (443757631/1000000000 : ℝ)^4111 ≤ (33892163708173/100000000000000 : ℝ)^3087 := by
    have hnat : (443757631 : ℕ)^4111*100000000000000^3087 ≤ 33892163708173^3087*1000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      443757631 1000000000 33892163708173 100000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4437576807/10000000000 : ℝ)^4111 ≤ (1059130273849/3125000000000 : ℝ)^3087 := by
    have hnat : (4437576807 : ℕ)^4111*3125000000000^3087 ≤ 1059130273849^3087*10000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4437576807 10000000000 1059130273849 3125000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4111/1024 : ℝ)) 4111 3087 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4271708571/10000000000 : ℝ), (443757631/1000000000 : ℝ), (4437576807/10000000000 : ℝ)] ![(3221566751279/10000000000000 : ℝ), (33892163708173/100000000000000 : ℝ), (1059130273849/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4271708571/10000000000 : ℝ)|^4111 ≤ (3221566751279/10000000000000 : ℝ)^3087
        have hw : |(4271708571/10000000000 : ℝ)|=(4271708571/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(443757631/1000000000 : ℝ)|^4111 ≤ (33892163708173/100000000000000 : ℝ)^3087
        have hw : |(443757631/1000000000 : ℝ)|=(443757631/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4437576807/10000000000 : ℝ)|^4111 ≤ (1059130273849/3125000000000 : ℝ)^3087
        have hw : |(4437576807/10000000000 : ℝ)|=(4437576807/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1029_box_8 (p : ℝ) (hpa : (8221/2048 : ℝ) ≤ p) (hpb : p ≤ (4111/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-574857577/2500000000 : ℝ)*x 0 + (5212858481/10000000000 : ℝ)*x 1 + (1077491641/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (574857577/2500000000 : ℝ)^4111 ≤ (2824170929161/20000000000000 : ℝ)^3087 := by
    have hnat : (574857577 : ℕ)^4111*20000000000000^3087 ≤ 2824170929161^3087*2500000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      574857577 2500000000 2824170929161 20000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5212858481/10000000000 : ℝ)^4111 ≤ (41997763533401/100000000000000 : ℝ)^3087 := by
    have hnat : (5212858481 : ℕ)^4111*100000000000000^3087 ≤ 41997763533401^3087*10000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5212858481 10000000000 41997763533401 100000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1077491641/2000000000 : ℝ)^4111 ≤ (8776276362469/20000000000000 : ℝ)^3087 := by
    have hnat : (1077491641 : ℕ)^4111*20000000000000^3087 ≤ 8776276362469^3087*2000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1077491641 2000000000 8776276362469 20000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4111/1024 : ℝ)) 4111 3087 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-574857577/2500000000 : ℝ), (5212858481/10000000000 : ℝ), (1077491641/2000000000 : ℝ)] ![(2824170929161/20000000000000 : ℝ), (41997763533401/100000000000000 : ℝ), (8776276362469/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-574857577/2500000000 : ℝ)|^4111 ≤ (2824170929161/20000000000000 : ℝ)^3087
        have hw : |(-574857577/2500000000 : ℝ)|=(574857577/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5212858481/10000000000 : ℝ)|^4111 ≤ (41997763533401/100000000000000 : ℝ)^3087
        have hw : |(5212858481/10000000000 : ℝ)|=(5212858481/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1077491641/2000000000 : ℝ)|^4111 ≤ (8776276362469/20000000000000 : ℝ)^3087
        have hw : |(1077491641/2000000000 : ℝ)|=(1077491641/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1029_box_9 (p : ℝ) (hpa : (8221/2048 : ℝ) ≤ p) (hpb : p ≤ (4111/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5287966157/10000000000 : ℝ)*x 0 + (-439987813/2000000000 : ℝ)*x 1 + (5387458047/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5287966157/10000000000 : ℝ)^4111 ≤ (133767239801/312500000000 : ℝ)^3087 := by
    have hnat : (5287966157 : ℕ)^4111*312500000000^3087 ≤ 133767239801^3087*10000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5287966157 10000000000 133767239801 312500000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (439987813/2000000000 : ℝ)^4111 ≤ (13313103144431/100000000000000 : ℝ)^3087 := by
    have hnat : (439987813 : ℕ)^4111*100000000000000^3087 ≤ 13313103144431^3087*2000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      439987813 2000000000 13313103144431 100000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5387458047/10000000000 : ℝ)^4111 ≤ (1371293128079/3125000000000 : ℝ)^3087 := by
    have hnat : (5387458047 : ℕ)^4111*3125000000000^3087 ≤ 1371293128079^3087*10000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5387458047 10000000000 1371293128079 3125000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4111/1024 : ℝ)) 4111 3087 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5287966157/10000000000 : ℝ), (-439987813/2000000000 : ℝ), (5387458047/10000000000 : ℝ)] ![(133767239801/312500000000 : ℝ), (13313103144431/100000000000000 : ℝ), (1371293128079/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5287966157/10000000000 : ℝ)|^4111 ≤ (133767239801/312500000000 : ℝ)^3087
        have hw : |(5287966157/10000000000 : ℝ)|=(5287966157/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-439987813/2000000000 : ℝ)|^4111 ≤ (13313103144431/100000000000000 : ℝ)^3087
        have hw : |(-439987813/2000000000 : ℝ)|=(439987813/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5387458047/10000000000 : ℝ)|^4111 ≤ (1371293128079/3125000000000 : ℝ)^3087
        have hw : |(5387458047/10000000000 : ℝ)|=(5387458047/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1029_box_10 (p : ℝ) (hpa : (8221/2048 : ℝ) ≤ p) (hpb : p ≤ (4111/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1057593303/2000000000 : ℝ)*x 0 + (5387458201/10000000000 : ℝ)*x 1 + (-2199938381/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1057593303/2000000000 : ℝ)^4111 ≤ (10701380148897/25000000000000 : ℝ)^3087 := by
    have hnat : (1057593303 : ℕ)^4111*25000000000000^3087 ≤ 10701380148897^3087*2000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1057593303 2000000000 10701380148897 25000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5387458201/10000000000 : ℝ)^4111 ≤ (43881381768957/100000000000000 : ℝ)^3087 := by
    have hnat : (5387458201 : ℕ)^4111*100000000000000^3087 ≤ 43881381768957^3087*10000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5387458201 10000000000 43881381768957 100000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2199938381/10000000000 : ℝ)^4111 ≤ (416034301003/3125000000000 : ℝ)^3087 := by
    have hnat : (2199938381 : ℕ)^4111*3125000000000^3087 ≤ 416034301003^3087*10000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2199938381 10000000000 416034301003 3125000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4111/1024 : ℝ)) 4111 3087 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1057593303/2000000000 : ℝ), (5387458201/10000000000 : ℝ), (-2199938381/10000000000 : ℝ)] ![(10701380148897/25000000000000 : ℝ), (43881381768957/100000000000000 : ℝ), (416034301003/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1057593303/2000000000 : ℝ)|^4111 ≤ (10701380148897/25000000000000 : ℝ)^3087
        have hw : |(1057593303/2000000000 : ℝ)|=(1057593303/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5387458201/10000000000 : ℝ)|^4111 ≤ (43881381768957/100000000000000 : ℝ)^3087
        have hw : |(5387458201/10000000000 : ℝ)|=(5387458201/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2199938381/10000000000 : ℝ)|^4111 ≤ (416034301003/3125000000000 : ℝ)^3087
        have hw : |(-2199938381/10000000000 : ℝ)|=(2199938381/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1029_box_11 (p : ℝ) (hpa : (8221/2048 : ℝ) ≤ p) (hpb : p ≤ (4111/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (22553267/50000000 : ℝ)*x 0 + (4317985491/10000000000 : ℝ)*x 1 + (4317985327/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (22553267/50000000 : ℝ)^4111 ≤ (34637454598873/100000000000000 : ℝ)^3087 := by
    have hnat : (22553267 : ℕ)^4111*100000000000000^3087 ≤ 34637454598873^3087*50000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      22553267 50000000 34637454598873 100000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4317985491/10000000000 : ℝ)^4111 ≤ (6536254703877/20000000000000 : ℝ)^3087 := by
    have hnat : (4317985491 : ℕ)^4111*20000000000000^3087 ≤ 6536254703877^3087*10000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4317985491 10000000000 6536254703877 20000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4317985327/10000000000 : ℝ)^4111 ≤ (16340635933193/50000000000000 : ℝ)^3087 := by
    have hnat : (4317985327 : ℕ)^4111*50000000000000^3087 ≤ 16340635933193^3087*10000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4317985327 10000000000 16340635933193 50000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4111/1024 : ℝ)) 4111 3087 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(22553267/50000000 : ℝ), (4317985491/10000000000 : ℝ), (4317985327/10000000000 : ℝ)] ![(34637454598873/100000000000000 : ℝ), (6536254703877/20000000000000 : ℝ), (16340635933193/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(22553267/50000000 : ℝ)|^4111 ≤ (34637454598873/100000000000000 : ℝ)^3087
        have hw : |(22553267/50000000 : ℝ)|=(22553267/50000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4317985491/10000000000 : ℝ)|^4111 ≤ (6536254703877/20000000000000 : ℝ)^3087
        have hw : |(4317985491/10000000000 : ℝ)|=(4317985491/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4317985327/10000000000 : ℝ)|^4111 ≤ (16340635933193/50000000000000 : ℝ)^3087
        have hw : |(4317985327/10000000000 : ℝ)|=(4317985327/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1029_box_12 (p : ℝ) (hpa : (8221/2048 : ℝ) ≤ p) (hpb : p ≤ (4111/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-10732959/50000000 : ℝ)*x 0 + (2721578521/5000000000 : ℝ)*x 1 + (5271537413/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (10732959/50000000 : ℝ)^4111 ≤ (2576983548811/20000000000000 : ℝ)^3087 := by
    have hnat : (10732959 : ℕ)^4111*20000000000000^3087 ≤ 2576983548811^3087*50000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      10732959 50000000 2576983548811 20000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2721578521/5000000000 : ℝ)^4111 ≤ (8897315468079/20000000000000 : ℝ)^3087 := by
    have hnat : (2721578521 : ℕ)^4111*20000000000000^3087 ≤ 8897315468079^3087*5000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2721578521 5000000000 8897315468079 20000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5271537413/10000000000 : ℝ)^4111 ≤ (42628504908083/100000000000000 : ℝ)^3087 := by
    have hnat : (5271537413 : ℕ)^4111*100000000000000^3087 ≤ 42628504908083^3087*10000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5271537413 10000000000 42628504908083 100000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4111/1024 : ℝ)) 4111 3087 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-10732959/50000000 : ℝ), (2721578521/5000000000 : ℝ), (5271537413/10000000000 : ℝ)] ![(2576983548811/20000000000000 : ℝ), (8897315468079/20000000000000 : ℝ), (42628504908083/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-10732959/50000000 : ℝ)|^4111 ≤ (2576983548811/20000000000000 : ℝ)^3087
        have hw : |(-10732959/50000000 : ℝ)|=(10732959/50000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2721578521/5000000000 : ℝ)|^4111 ≤ (8897315468079/20000000000000 : ℝ)^3087
        have hw : |(2721578521/5000000000 : ℝ)|=(2721578521/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5271537413/10000000000 : ℝ)|^4111 ≤ (42628504908083/100000000000000 : ℝ)^3087
        have hw : |(5271537413/10000000000 : ℝ)|=(5271537413/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1029_box_13 (p : ℝ) (hpa : (8221/2048 : ℝ) ≤ p) (hpb : p ≤ (4111/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5370077591/10000000000 : ℝ)*x 0 + (-140320669/625000000 : ℝ)*x 1 + (1317884409/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5370077591/10000000000 : ℝ)^4111 ≤ (43692956287669/100000000000000 : ℝ)^3087 := by
    have hnat : (5370077591 : ℕ)^4111*100000000000000^3087 ≤ 43692956287669^3087*10000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5370077591 10000000000 43692956287669 100000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (140320669/625000000 : ℝ)^4111 ≤ (13678536385519/100000000000000 : ℝ)^3087 := by
    have hnat : (140320669 : ℕ)^4111*100000000000000^3087 ≤ 13678536385519^3087*625000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      140320669 625000000 13678536385519 100000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1317884409/2500000000 : ℝ)^4111 ≤ (42628507309561/100000000000000 : ℝ)^3087 := by
    have hnat : (1317884409 : ℕ)^4111*100000000000000^3087 ≤ 42628507309561^3087*2500000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1317884409 2500000000 42628507309561 100000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4111/1024 : ℝ)) 4111 3087 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5370077591/10000000000 : ℝ), (-140320669/625000000 : ℝ), (1317884409/2500000000 : ℝ)] ![(43692956287669/100000000000000 : ℝ), (13678536385519/100000000000000 : ℝ), (42628507309561/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5370077591/10000000000 : ℝ)|^4111 ≤ (43692956287669/100000000000000 : ℝ)^3087
        have hw : |(5370077591/10000000000 : ℝ)|=(5370077591/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-140320669/625000000 : ℝ)|^4111 ≤ (13678536385519/100000000000000 : ℝ)^3087
        have hw : |(-140320669/625000000 : ℝ)|=(140320669/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1317884409/2500000000 : ℝ)|^4111 ≤ (42628507309561/100000000000000 : ℝ)^3087
        have hw : |(1317884409/2500000000 : ℝ)|=(1317884409/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1029_box_14 (p : ℝ) (hpa : (8221/2048 : ℝ) ≤ p) (hpb : p ≤ (4111/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5370077207/10000000000 : ℝ)*x 0 + (1054307449/2000000000 : ℝ)*x 1 + (-280641467/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5370077207/10000000000 : ℝ)^4111 ≤ (43692952126907/100000000000000 : ℝ)^3087 := by
    have hnat : (5370077207 : ℕ)^4111*100000000000000^3087 ≤ 43692952126907^3087*10000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5370077207 10000000000 43692952126907 100000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1054307449/2000000000 : ℝ)^4111 ≤ (42628503098899/100000000000000 : ℝ)^3087 := by
    have hnat : (1054307449 : ℕ)^4111*100000000000000^3087 ≤ 42628503098899^3087*2000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1054307449 2000000000 42628503098899 100000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (280641467/1250000000 : ℝ)^4111 ≤ (13678544758663/100000000000000 : ℝ)^3087 := by
    have hnat : (280641467 : ℕ)^4111*100000000000000^3087 ≤ 13678544758663^3087*1250000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      280641467 1250000000 13678544758663 100000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4111/1024 : ℝ)) 4111 3087 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5370077207/10000000000 : ℝ), (1054307449/2000000000 : ℝ), (-280641467/1250000000 : ℝ)] ![(43692952126907/100000000000000 : ℝ), (42628503098899/100000000000000 : ℝ), (13678544758663/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5370077207/10000000000 : ℝ)|^4111 ≤ (43692952126907/100000000000000 : ℝ)^3087
        have hw : |(5370077207/10000000000 : ℝ)|=(5370077207/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1054307449/2000000000 : ℝ)|^4111 ≤ (42628503098899/100000000000000 : ℝ)^3087
        have hw : |(1054307449/2000000000 : ℝ)|=(1054307449/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-280641467/1250000000 : ℝ)|^4111 ≤ (13678544758663/100000000000000 : ℝ)^3087
        have hw : |(-280641467/1250000000 : ℝ)|=(280641467/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1029_box_15 (p : ℝ) (hpa : (8221/2048 : ℝ) ≤ p) (hpb : p ≤ (4111/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4253792803/10000000000 : ℝ)*x 0 + (4446413279/10000000000 : ℝ)*x 1 + (4446412487/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4253792803/10000000000 : ℝ)^4111 ≤ (16017929695013/50000000000000 : ℝ)^3087 := by
    have hnat : (4253792803 : ℕ)^4111*50000000000000^3087 ≤ 16017929695013^3087*10000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4253792803 10000000000 16017929695013 50000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4446413279/10000000000 : ℝ)^4111 ≤ (16991037164273/50000000000000 : ℝ)^3087 := by
    have hnat : (4446413279 : ℕ)^4111*50000000000000^3087 ≤ 16991037164273^3087*10000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4446413279 10000000000 16991037164273 50000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4446412487/10000000000 : ℝ)^4111 ≤ (6796413253557/20000000000000 : ℝ)^3087 := by
    have hnat : (4446412487 : ℕ)^4111*20000000000000^3087 ≤ 6796413253557^3087*10000000000^4111 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4446412487 10000000000 6796413253557 20000000000000 4111 3087 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4111/1024 : ℝ)) 4111 3087 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4253792803/10000000000 : ℝ), (4446413279/10000000000 : ℝ), (4446412487/10000000000 : ℝ)] ![(16017929695013/50000000000000 : ℝ), (16991037164273/50000000000000 : ℝ), (6796413253557/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4253792803/10000000000 : ℝ)|^4111 ≤ (16017929695013/50000000000000 : ℝ)^3087
        have hw : |(4253792803/10000000000 : ℝ)|=(4253792803/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4446413279/10000000000 : ℝ)|^4111 ≤ (16991037164273/50000000000000 : ℝ)^3087
        have hw : |(4446413279/10000000000 : ℝ)|=(4446413279/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4446412487/10000000000 : ℝ)|^4111 ≤ (6796413253557/20000000000000 : ℝ)^3087
        have hw : |(4446412487/10000000000 : ℝ)|=(4446412487/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1029_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (8221/2048 : ℝ) ≤ p) (hpb : p ≤ (4111/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (147273791/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (13979/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (14/125 : ℝ)*pair X i i ≤ pair X i h) :
    -(62223/100000 : ℝ) ≤ X 0 0 ∧ X 0 0 ≤ -(59213/100000 : ℝ) ∧ (15891/20000 : ℝ) ≤ X 0 1 ∧ X 0 1 ≤ (20717/25000 : ℝ) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (13979/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (14/125 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (13979/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (14/125 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (13979/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (14/125 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (13979/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (14/125 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (13979/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (14/125 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (13979/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (14/125 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (14/125 : ℝ) ^ (8221/2048 : ℝ) ≤ (7627441293259681/50000000000000000000 : ℝ) := by
    have hpowers : (14/125 : ℝ)^8221 ≤ (7627441293259681/50000000000000000000 : ℝ)^2048 := by
      have hnat : (14 : ℕ)^8221*50000000000000000000^2048 ≤ 7627441293259681^2048*125^8221 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        14 125 7627441293259681 50000000000000000000 8221 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (14/125 : ℝ)) (X := (7627441293259681/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 8221 2048 (by norm_num) hpowers
    exact h
  have hpowhi : (13979/100000 : ℝ) ^ (8221/2048 : ℝ) ≤ (18568389263815621/50000000000000000000 : ℝ) := by
    have hpowers : (13979/100000 : ℝ)^8221 ≤ (18568389263815621/50000000000000000000 : ℝ)^2048 := by
      have hnat : (13979 : ℕ)^8221*50000000000000000000^2048 ≤ 18568389263815621^2048*100000^8221 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        13979 100000 18568389263815621 50000000000000000000 8221 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (13979/100000 : ℝ)) (X := (18568389263815621/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 8221 2048 (by norm_num) hpowers
    exact h
  have hcorner00 : (25007627441293259681/25000000000000000000 : ℝ) ≤ (5000379983232253/5000000000000000 : ℝ) ^ (8221/2048 : ℝ) := by
    have hpowers : (25007627441293259681/25000000000000000000 : ℝ)^2048 ≤ (5000379983232253/5000000000000000 : ℝ)^8221 := by
      have hnat : (25007627441293259681 : ℕ)^2048*5000000000000000^8221 ≤ 5000379983232253^8221*25000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25007627441293259681 25000000000000000000 5000379983232253 5000000000000000 2048 8221 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000379983232253/5000000000000000 : ℝ)) (X := (25007627441293259681/25000000000000000000 : ℝ)) (by norm_num) 8221 2048 (by norm_num) hpowers
    exact h
  have hcorner10 : (25013097915278537651/25000000000000000000 : ℝ) ≤ (5000652457261279/5000000000000000 : ℝ) ^ (8221/2048 : ℝ) := by
    have hpowers : (25013097915278537651/25000000000000000000 : ℝ)^2048 ≤ (5000652457261279/5000000000000000 : ℝ)^8221 := by
      have hnat : (25013097915278537651 : ℕ)^2048*5000000000000000^8221 ≤ 5000652457261279^8221*25000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25013097915278537651 25000000000000000000 5000652457261279 5000000000000000 2048 8221 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000652457261279/5000000000000000 : ℝ)) (X := (25013097915278537651/25000000000000000000 : ℝ)) (by norm_num) 8221 2048 (by norm_num) hpowers
    exact h
  have hcorner11 : (25018568389263815621/25000000000000000000 : ℝ) ≤ (1000184986258061/1000000000000000 : ℝ) ^ (8221/2048 : ℝ) := by
    have hpowers : (25018568389263815621/25000000000000000000 : ℝ)^2048 ≤ (1000184986258061/1000000000000000 : ℝ)^8221 := by
      have hnat : (25018568389263815621 : ℕ)^2048*1000000000000000^8221 ≤ 1000184986258061^8221*25000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25018568389263815621 25000000000000000000 1000184986258061 1000000000000000 2048 8221 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1000184986258061/1000000000000000 : ℝ)) (X := (25018568389263815621/25000000000000000000 : ℝ)) (by norm_num) 8221 2048 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(7627441293259681/50000000000000000000 : ℝ) ≤ ((1984278936450321241/1985000000000000000 : ℝ)+2*(136237014513/69475000000000 : ℝ)*(14/125 : ℝ))^(8221/2048 : ℝ) := by
    rw [show (1984278936450321241/1985000000000000000 : ℝ)+2*(136237014513/69475000000000 : ℝ)*(14/125 : ℝ)=(5000379983232253/5000000000000000 : ℝ) by norm_num, show 1+2*(7627441293259681/50000000000000000000 : ℝ)=(25007627441293259681/25000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(18568389263815621/50000000000000000000 : ℝ)+(7627441293259681/50000000000000000000 : ℝ) ≤ ((1984278936450321241/1985000000000000000 : ℝ)+(136237014513/69475000000000 : ℝ)*((13979/100000 : ℝ)+(14/125 : ℝ)))^(8221/2048 : ℝ) := by
    rw [show (1984278936450321241/1985000000000000000 : ℝ)+(136237014513/69475000000000 : ℝ)*((13979/100000 : ℝ)+(14/125 : ℝ))=(5000652457261279/5000000000000000 : ℝ) by norm_num, show 1+(18568389263815621/50000000000000000000 : ℝ)+(7627441293259681/50000000000000000000 : ℝ)=(25013097915278537651/25000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(18568389263815621/50000000000000000000 : ℝ) ≤ ((1984278936450321241/1985000000000000000 : ℝ)+2*(136237014513/69475000000000 : ℝ)*(13979/100000 : ℝ))^(8221/2048 : ℝ) := by
    rw [show (1984278936450321241/1985000000000000000 : ℝ)+2*(136237014513/69475000000000 : ℝ)*(13979/100000 : ℝ)=(1000184986258061/1000000000000000 : ℝ) by norm_num, show 1+2*(18568389263815621/50000000000000000000 : ℝ)=(25018568389263815621/25000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (1984278936450321241/1985000000000000000 : ℝ)*(X 1 0+X 2 0)+(136237014513/69475000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8221/2048 : ℝ)) (lo := (14/125 : ℝ)) (hi := (13979/100000 : ℝ)) (c := (1984278936450321241/1985000000000000000 : ℝ)) (alpha := (136237014513/69475000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (1984278936450321241/1985000000000000000 : ℝ)*(X 0 1+X 2 1)+(136237014513/69475000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8221/2048 : ℝ)) (lo := (14/125 : ℝ)) (hi := (13979/100000 : ℝ)) (c := (1984278936450321241/1985000000000000000 : ℝ)) (alpha := (136237014513/69475000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (1984278936450321241/1985000000000000000 : ℝ)*(X 0 2+X 1 2)+(136237014513/69475000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8221/2048 : ℝ)) (lo := (14/125 : ℝ)) (hi := (13979/100000 : ℝ)) (c := (1984278936450321241/1985000000000000000 : ℝ)) (alpha := (136237014513/69475000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-418272541/2000000000 : ℝ)*X 0 0+(2688931551/5000000000 : ℝ)*X 0 1+(1344465711/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1029_box_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((2647383419/5000000000 : ℝ)*X 1 0+(-2203749693/10000000000 : ℝ)*X 1 1+(5377863007/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1029_box_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5294766899/10000000000 : ℝ)*X 2 0+(1075572593/2000000000 : ℝ)*X 2 1+(-2203749669/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1029_box_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((140301933/312500000 : ℝ)*X 0 0+(2164310867/5000000000 : ℝ)*X 0 1+(2164310831/5000000000 : ℝ)*X 0 2+(140301933/312500000 : ℝ)*X 1 0+(2164310867/5000000000 : ℝ)*X 1 1+(2164310831/5000000000 : ℝ)*X 1 2+(140301933/312500000 : ℝ)*X 2 0+(2164310867/5000000000 : ℝ)*X 2 1+(2164310831/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1029_box_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-470853129/2000000000 : ℝ)*X 0 0+(2639758773/5000000000 : ℝ)*X 0 1+(5279517969/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1029_box_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((5364427057/10000000000 : ℝ)*X 1 0+(-1121040419/5000000000 : ℝ)*X 1 1+(5279517297/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1029_box_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5364426343/10000000000 : ℝ)*X 2 0+(263975907/500000000 : ℝ)*X 2 1+(-70065021/312500000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1029_box_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4271708571/10000000000 : ℝ)*X 0 0+(443757631/1000000000 : ℝ)*X 0 1+(4437576807/10000000000 : ℝ)*X 0 2+(4271708571/10000000000 : ℝ)*X 1 0+(443757631/1000000000 : ℝ)*X 1 1+(4437576807/10000000000 : ℝ)*X 1 2+(4271708571/10000000000 : ℝ)*X 2 0+(443757631/1000000000 : ℝ)*X 2 1+(4437576807/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1029_box_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp8 : ((-574857577/2500000000 : ℝ)*X 0 0+(5212858481/10000000000 : ℝ)*X 0 1+(1077491641/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1029_box_8 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp9 : ((5287966157/10000000000 : ℝ)*X 1 0+(-439987813/2000000000 : ℝ)*X 1 1+(5387458047/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1029_box_9 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp10 : ((1057593303/2000000000 : ℝ)*X 2 0+(5387458201/10000000000 : ℝ)*X 2 1+(-2199938381/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1029_box_10 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp11 : ((22553267/50000000 : ℝ)*X 0 0+(4317985491/10000000000 : ℝ)*X 0 1+(4317985327/10000000000 : ℝ)*X 0 2+(22553267/50000000 : ℝ)*X 1 0+(4317985491/10000000000 : ℝ)*X 1 1+(4317985327/10000000000 : ℝ)*X 1 2+(22553267/50000000 : ℝ)*X 2 0+(4317985491/10000000000 : ℝ)*X 2 1+(4317985327/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1029_box_11 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp12 : ((-10732959/50000000 : ℝ)*X 0 0+(2721578521/5000000000 : ℝ)*X 0 1+(5271537413/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1029_box_12 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp13 : ((5370077591/10000000000 : ℝ)*X 1 0+(-140320669/625000000 : ℝ)*X 1 1+(1317884409/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1029_box_13 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp14 : ((5370077207/10000000000 : ℝ)*X 2 0+(1054307449/2000000000 : ℝ)*X 2 1+(-280641467/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1029_box_14 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp15 : ((4253792803/10000000000 : ℝ)*X 0 0+(4446413279/10000000000 : ℝ)*X 0 1+(4446412487/10000000000 : ℝ)*X 0 2+(4253792803/10000000000 : ℝ)*X 1 0+(4446413279/10000000000 : ℝ)*X 1 1+(4446412487/10000000000 : ℝ)*X 1 2+(4253792803/10000000000 : ℝ)*X 2 0+(4446413279/10000000000 : ℝ)*X 2 1+(4446412487/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1029_box_15 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  refine ⟨?_,?_,?_,?_⟩
  ·
    have hcertificate_margin : (-62223/100000 : ℝ) ≤ (-43227789386272512471852223987653/69475000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (34483131/20000000000000 : ℝ)*(upper1) + (9035147/5000000000000 : ℝ)*(upper2) + (83835599/100000000000000 : ℝ)*(lower4) + (165975029/50000000000000 : ℝ)*(upper5) + (382514236711091/10000000000000 : ℝ)*(major0) + (382514236711091/10000000000000 : ℝ)*(major1) + (382514236711091/10000000000000 : ℝ)*(major2) + (4284341759/25000000000000 : ℝ)*(sp1) + (1554266053/50000000000000 : ℝ)*(sp2) + (18804313169/100000000000000 : ℝ)*(sp3) + (634215602008407/12500000000000 : ℝ)*(sp4) + (253685383935011/5000000000000 : ℝ)*(sp5) + (101474434150703/2000000000000 : ℝ)*(sp6) + (2597281327052981/100000000000000 : ℝ)*(sp7) + (51946002627323/2000000000000 : ℝ)*(f.failure) + (634215602008407/12500000000000 : ℝ)*(f.sum) + (256008640941/2779000000000000000000000000 : ℝ)*base66 + (2469614225438287517/138950000000000000000000000000000 : ℝ)*base67 + (1433181634969137517/138950000000000000000000000000000 : ℝ)*base69 + (1092520016168837517/138950000000000000000000000000000 : ℝ)*base71 + (1003791567859/347375000000000000000000000 : ℝ)*base73 + (1115150161553537517/138950000000000000000000000000000 : ℝ)*base75 + (1929136432716637517/138950000000000000000000000000000 : ℝ)*base77 + (1536509185067987517/138950000000000000000000000000000 : ℝ)*base79 + (2733338647177/555800000000000000000000000 : ℝ)*base82 + (1608507/200000000000000000000 : ℝ)*base90 + (1608507/200000000000000000000 : ℝ)*base92 + (1608507/200000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (59213/100000 : ℝ) ≤ (14692947454215404552437398509343/24812500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (39535759/100000000000000 : ℝ)*(lower1) + (1167511/2000000000000 : ℝ)*(upper4) + (30607233/50000000000000 : ℝ)*(lower5) + (971859600144853/25000000000000 : ℝ)*(major0) + (971859600144853/25000000000000 : ℝ)*(major1) + (971859600144853/25000000000000 : ℝ)*(major2) + (40924266775071/800000000000 : ℝ)*(sp0) + (1023106922710461/20000000000000 : ℝ)*(sp1) + (2557765356497109/50000000000000 : ℝ)*(sp2) + (1319797239019957/50000000000000 : ℝ)*(sp3) + (3949572243/100000000000000 : ℝ)*(sp5) + (785013033/10000000000000 : ℝ)*(sp6) + (5123615897/100000000000000 : ℝ)*(sp7) + (5216240673/100000000000000 : ℝ)*(sp8) + (2639599601655811/100000000000000 : ℝ)*(f.failure) + (1278884640781137/25000000000000 : ℝ)*(f.sum) + (482086823953/496250000000000000000000000 : ℝ)*base65 + (386924269918997573/49625000000000000000000000000000 : ℝ)*base67 + (241991405332622573/49625000000000000000000000000000 : ℝ)*base69 + (168428119182622573/49625000000000000000000000000000 : ℝ)*base71 + (1282677106163/1985000000000000000000000000 : ℝ)*base74 + (389136684222997573/49625000000000000000000000000000 : ℝ)*base75 + (214964819906747573/49625000000000000000000000000000 : ℝ)*base77 + (455702306296622573/49625000000000000000000000000000 : ℝ)*base79 + (5390886148807/1985000000000000000000000000 : ℝ)*base81 + (36850499/10000000000000000000000 : ℝ)*base90 + (36850499/10000000000000000000000 : ℝ)*base92 + (36850499/10000000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (15891/20000 : ℝ) ≤ (19715370002843798442194990396619/24812500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (72756349/50000000000000 : ℝ)*(upper0) + (28908993/50000000000000 : ℝ)*(lower3) + (113672327/25000000000000 : ℝ)*(upper4) + (1088933232726653/25000000000000 : ℝ)*(major0) + (1088933232726653/25000000000000 : ℝ)*(major1) + (1088933232726653/25000000000000 : ℝ)*(major2) + (13371349987/20000000000000 : ℝ)*(sp1) + (433968658997/100000000000000 : ℝ)*(sp2) + (47571868033/25000000000000 : ℝ)*(sp3) + (2242544917/25000000000000 : ℝ)*(sp4) + (44745281372087/781250000000 : ℝ)*(sp8) + (1431834532264217/25000000000000 : ℝ)*(sp9) + (2863485508573903/50000000000000 : ℝ)*(sp10) + (295738478500401/10000000000000 : ℝ)*(sp11) + (1478787536238071/50000000000000 : ℝ)*(f.failure) + (5727404985806803/100000000000000 : ℝ)*(f.sum) + (4553570971111/3473750000000000000000000000 : ℝ)*base65 + (2138219064630295389/347375000000000000000000000000000 : ℝ)*base68 + (1654207194459795389/347375000000000000000000000000000 : ℝ)*base70 + (650506375608295389/347375000000000000000000000000000 : ℝ)*base72 + (353506467297239/13895000000000000000000000000 : ℝ)*base73 + (2762642945083829611/347375000000000000000000000000000 : ℝ)*base75 + (1018301671517420389/347375000000000000000000000000000 : ℝ)*base78 + (12682740967833079611/347375000000000000000000000000000 : ℝ)*base79 + (4055695749801/13895000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base83 + (5302839/5000000000000000000000 : ℝ)*base90 + (5302839/5000000000000000000000 : ℝ)*base92 + (5302839/5000000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (-20717/25000 : ℝ) ≤ (-287852538652944668151658857554907/347375000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (266785433/50000000000000 : ℝ)*(lower0) + (71123933/100000000000000 : ℝ)*(upper3) + (130934451/20000000000000 : ℝ)*(lower4) + (2195028333623313/50000000000000 : ℝ)*(major0) + (2195028333623313/50000000000000 : ℝ)*(major1) + (2195028333623313/50000000000000 : ℝ)*(major2) + (483290487/2500000000000 : ℝ)*(sp0) + (183879201697/100000000000000 : ℝ)*(sp5) + (946444002867/100000000000000 : ℝ)*(sp6) + (286105046819/100000000000000 : ℝ)*(sp7) + (364177159260997/6250000000000 : ℝ)*(sp12) + (728333750074217/12500000000000 : ℝ)*(sp13) + (2912953717896283/50000000000000 : ℝ)*(sp14) + (745148759954501/25000000000000 : ℝ)*(sp15) + (2980881144864823/100000000000000 : ℝ)*(f.failure) + (5826853879795433/100000000000000 : ℝ)*(f.sum) + (37627313916043/13895000000000000000000000000 : ℝ)*base66 + (1001117623908140031/694750000000000000000000000000000 : ℝ)*base67 + (2983710256699890031/694750000000000000000000000000000 : ℝ)*base69 + (3984118398557859969/694750000000000000000000000000000 : ℝ)*base72 + (6350074046877/868437500000000000000000000 : ℝ)*base73 + (5227962268602859969/694750000000000000000000000000000 : ℝ)*base76 + (2193944150258359969/694750000000000000000000000000000 : ℝ)*base78 + (1445338277985359969/694750000000000000000000000000000 : ℝ)*base80 + (16841197324943/13895000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base84 + (65753993/10000000000000000000000 : ℝ)*base89 + (65753993/10000000000000000000000 : ℝ)*base91 + (65753993/10000000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1029_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (8221/2048 : ℝ) ≤ p) (hpb : p ≤ (4111/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (147273791/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (13979/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (14/125 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62223/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(59213/100000 : ℝ) else (15891/20000 : ℝ) ≤ X j i ∧ X j i ≤ (20717/25000 : ℝ) := by
  exact frame_box_of_interval_base (base_rectangle_w1029_box p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (8221/2048 : ℝ) ≤ p) (hpb : p ≤ (4111/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (147273791/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (13979/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (14/125 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62223/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(59213/100000 : ℝ) else (15891/20000 : ℝ) ≤ X j i ∧ X j i ≤ (20717/25000 : ℝ) := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_w1029_box p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution

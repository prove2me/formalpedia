-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1525_b1
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T00:04:04.860544+00:00
-- url     : https://prove2.me/submissions/6578f5ef-5c61-49b6-8273-888863c24658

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
theorem support_rectangle_w1525_s3_0 (p : ℝ) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-231069267/1250000000 : ℝ)*x 0 + (2717184233/5000000000 : ℝ)*x 1 + (651966047/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (231069267/1250000000 : ℝ)^4547 ≤ (11316929493889/100000000000000 : ℝ)^3523 := by
    have hnat : (231069267 : ℕ)^4547*100000000000000^3523 ≤ 11316929493889^3523*1250000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      231069267 1250000000 11316929493889 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2717184233/5000000000 : ℝ)^4547 ≤ (9103264191601/20000000000000 : ℝ)^3523 := by
    have hnat : (2717184233 : ℕ)^4547*20000000000000^3523 ≤ 9103264191601^3523*5000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2717184233 5000000000 9103264191601 20000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (651966047/1250000000 : ℝ)^4547 ≤ (43166749542263/100000000000000 : ℝ)^3523 := by
    have hnat : (651966047 : ℕ)^4547*100000000000000^3523 ≤ 43166749542263^3523*1250000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      651966047 1250000000 43166749542263 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4547/1024 : ℝ)) 4547 3523 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-231069267/1250000000 : ℝ), (2717184233/5000000000 : ℝ), (651966047/1250000000 : ℝ)] ![(11316929493889/100000000000000 : ℝ), (9103264191601/20000000000000 : ℝ), (43166749542263/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-231069267/1250000000 : ℝ)|^4547 ≤ (11316929493889/100000000000000 : ℝ)^3523
        have hw : |(-231069267/1250000000 : ℝ)|=(231069267/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2717184233/5000000000 : ℝ)|^4547 ≤ (9103264191601/20000000000000 : ℝ)^3523
        have hw : |(2717184233/5000000000 : ℝ)|=(2717184233/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(651966047/1250000000 : ℝ)|^4547 ≤ (43166749542263/100000000000000 : ℝ)^3523
        have hw : |(651966047/1250000000 : ℝ)|=(651966047/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1525_s3_1 (p : ℝ) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5351598951/10000000000 : ℝ)*x 0 + (-1960568017/10000000000 : ℝ)*x 1 + (208629131/400000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5351598951/10000000000 : ℝ)^4547 ≤ (44623560545219/100000000000000 : ℝ)^3523 := by
    have hnat : (5351598951 : ℕ)^4547*100000000000000^3523 ≤ 44623560545219^3523*10000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5351598951 10000000000 44623560545219 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1960568017/10000000000 : ℝ)^4547 ≤ (2441938197139/20000000000000 : ℝ)^3523 := by
    have hnat : (1960568017 : ℕ)^4547*20000000000000^3523 ≤ 2441938197139^3523*10000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1960568017 10000000000 2441938197139 20000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (208629131/400000000 : ℝ)^4547 ≤ (10791687115849/25000000000000 : ℝ)^3523 := by
    have hnat : (208629131 : ℕ)^4547*25000000000000^3523 ≤ 10791687115849^3523*400000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      208629131 400000000 10791687115849 25000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4547/1024 : ℝ)) 4547 3523 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5351598951/10000000000 : ℝ), (-1960568017/10000000000 : ℝ), (208629131/400000000 : ℝ)] ![(44623560545219/100000000000000 : ℝ), (2441938197139/20000000000000 : ℝ), (10791687115849/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5351598951/10000000000 : ℝ)|^4547 ≤ (44623560545219/100000000000000 : ℝ)^3523
        have hw : |(5351598951/10000000000 : ℝ)|=(5351598951/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1960568017/10000000000 : ℝ)|^4547 ≤ (2441938197139/20000000000000 : ℝ)^3523
        have hw : |(-1960568017/10000000000 : ℝ)|=(1960568017/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(208629131/400000000 : ℝ)|^4547 ≤ (10791687115849/25000000000000 : ℝ)^3523
        have hw : |(208629131/400000000 : ℝ)|=(208629131/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1525_s3_2 (p : ℝ) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2675799537/5000000000 : ℝ)*x 0 + (2607864069/5000000000 : ℝ)*x 1 + (-980284017/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2675799537/5000000000 : ℝ)^4547 ≤ (8924712373789/20000000000000 : ℝ)^3523 := by
    have hnat : (2675799537 : ℕ)^4547*20000000000000^3523 ≤ 8924712373789^3523*5000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2675799537 5000000000 8924712373789 20000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2607864069/5000000000 : ℝ)^4547 ≤ (21583373499991/50000000000000 : ℝ)^3523 := by
    have hnat : (2607864069 : ℕ)^4547*50000000000000^3523 ≤ 21583373499991^3523*5000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2607864069 5000000000 21583373499991 50000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (980284017/5000000000 : ℝ)^4547 ≤ (12209691122337/100000000000000 : ℝ)^3523 := by
    have hnat : (980284017 : ℕ)^4547*100000000000000^3523 ≤ 12209691122337^3523*5000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      980284017 5000000000 12209691122337 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4547/1024 : ℝ)) 4547 3523 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2675799537/5000000000 : ℝ), (2607864069/5000000000 : ℝ), (-980284017/5000000000 : ℝ)] ![(8924712373789/20000000000000 : ℝ), (21583373499991/50000000000000 : ℝ), (12209691122337/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2675799537/5000000000 : ℝ)|^4547 ≤ (8924712373789/20000000000000 : ℝ)^3523
        have hw : |(2675799537/5000000000 : ℝ)|=(2675799537/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2607864069/5000000000 : ℝ)|^4547 ≤ (21583373499991/50000000000000 : ℝ)^3523
        have hw : |(2607864069/5000000000 : ℝ)|=(2607864069/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-980284017/5000000000 : ℝ)|^4547 ≤ (12209691122337/100000000000000 : ℝ)^3523
        have hw : |(-980284017/5000000000 : ℝ)|=(980284017/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1525_s3_3 (p : ℝ) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1065872133/2500000000 : ℝ)*x 0 + (4019487491/10000000000 : ℝ)*x 1 + (1129954473/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1065872133/2500000000 : ℝ)^4547 ≤ (16638804565049/50000000000000 : ℝ)^3523 := by
    have hnat : (1065872133 : ℕ)^4547*50000000000000^3523 ≤ 16638804565049^3523*2500000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1065872133 2500000000 16638804565049 50000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4019487491/10000000000 : ℝ)^4547 ≤ (30840285523181/100000000000000 : ℝ)^3523 := by
    have hnat : (4019487491 : ℕ)^4547*100000000000000^3523 ≤ 30840285523181^3523*10000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4019487491 10000000000 30840285523181 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1129954473/2500000000 : ℝ)^4547 ≤ (2242631583089/6250000000000 : ℝ)^3523 := by
    have hnat : (1129954473 : ℕ)^4547*6250000000000^3523 ≤ 2242631583089^3523*2500000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1129954473 2500000000 2242631583089 6250000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4547/1024 : ℝ)) 4547 3523 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1065872133/2500000000 : ℝ), (4019487491/10000000000 : ℝ), (1129954473/2500000000 : ℝ)] ![(16638804565049/50000000000000 : ℝ), (30840285523181/100000000000000 : ℝ), (2242631583089/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1065872133/2500000000 : ℝ)|^4547 ≤ (16638804565049/50000000000000 : ℝ)^3523
        have hw : |(1065872133/2500000000 : ℝ)|=(1065872133/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4019487491/10000000000 : ℝ)|^4547 ≤ (30840285523181/100000000000000 : ℝ)^3523
        have hw : |(4019487491/10000000000 : ℝ)|=(4019487491/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1129954473/2500000000 : ℝ)|^4547 ≤ (2242631583089/6250000000000 : ℝ)^3523
        have hw : |(1129954473/2500000000 : ℝ)|=(1129954473/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1525_s3_4 (p : ℝ) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-14788679/80000000 : ℝ)*x 0 + (5216884749/10000000000 : ℝ)*x 1 + (5433203271/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (14788679/80000000 : ℝ)^4547 ≤ (5658586189119/50000000000000 : ℝ)^3523 := by
    have hnat : (14788679 : ℕ)^4547*50000000000000^3523 ≤ 5658586189119^3523*80000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      14788679 80000000 5658586189119 50000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5216884749/10000000000 : ℝ)^4547 ≤ (43179102149353/100000000000000 : ℝ)^3523 := by
    have hnat : (5216884749 : ℕ)^4547*100000000000000^3523 ≤ 43179102149353^3523*10000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5216884749 10000000000 43179102149353 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5433203271/10000000000 : ℝ)^4547 ≤ (22751862728321/50000000000000 : ℝ)^3523 := by
    have hnat : (5433203271 : ℕ)^4547*50000000000000^3523 ≤ 22751862728321^3523*10000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5433203271 10000000000 22751862728321 50000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4547/1024 : ℝ)) 4547 3523 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-14788679/80000000 : ℝ), (5216884749/10000000000 : ℝ), (5433203271/10000000000 : ℝ)] ![(5658586189119/50000000000000 : ℝ), (43179102149353/100000000000000 : ℝ), (22751862728321/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-14788679/80000000 : ℝ)|^4547 ≤ (5658586189119/50000000000000 : ℝ)^3523
        have hw : |(-14788679/80000000 : ℝ)|=(14788679/80000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5216884749/10000000000 : ℝ)|^4547 ≤ (43179102149353/100000000000000 : ℝ)^3523
        have hw : |(5216884749/10000000000 : ℝ)|=(5216884749/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5433203271/10000000000 : ℝ)|^4547 ≤ (22751862728321/50000000000000 : ℝ)^3523
        have hw : |(5433203271/10000000000 : ℝ)|=(5433203271/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1525_s3_5 (p : ℝ) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2647046007/5000000000 : ℝ)*x 0 + (-1743093031/10000000000 : ℝ)*x 1 + (1086640653/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2647046007/5000000000 : ℝ)^4547 ≤ (5500704986483/12500000000000 : ℝ)^3523 := by
    have hnat : (2647046007 : ℕ)^4547*12500000000000^3523 ≤ 5500704986483^3523*5000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2647046007 5000000000 5500704986483 12500000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1743093031/10000000000 : ℝ)^4547 ≤ (2622658674689/25000000000000 : ℝ)^3523 := by
    have hnat : (1743093031 : ℕ)^4547*25000000000000^3523 ≤ 2622658674689^3523*10000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1743093031 10000000000 2622658674689 25000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1086640653/2000000000 : ℝ)^4547 ≤ (22751862695893/50000000000000 : ℝ)^3523 := by
    have hnat : (1086640653 : ℕ)^4547*50000000000000^3523 ≤ 22751862695893^3523*2000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1086640653 2000000000 22751862695893 50000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4547/1024 : ℝ)) 4547 3523 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2647046007/5000000000 : ℝ), (-1743093031/10000000000 : ℝ), (1086640653/2000000000 : ℝ)] ![(5500704986483/12500000000000 : ℝ), (2622658674689/25000000000000 : ℝ), (22751862695893/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2647046007/5000000000 : ℝ)|^4547 ≤ (5500704986483/12500000000000 : ℝ)^3523
        have hw : |(2647046007/5000000000 : ℝ)|=(2647046007/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1743093031/10000000000 : ℝ)|^4547 ≤ (2622658674689/25000000000000 : ℝ)^3523
        have hw : |(-1743093031/10000000000 : ℝ)|=(1743093031/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1086640653/2000000000 : ℝ)|^4547 ≤ (22751862695893/50000000000000 : ℝ)^3523
        have hw : |(1086640653/2000000000 : ℝ)|=(1086640653/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1525_s3_6 (p : ℝ) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1058818389/2000000000 : ℝ)*x 0 + (2716601677/5000000000 : ℝ)*x 1 + (-1743093003/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1058818389/2000000000 : ℝ)^4547 ≤ (22002819575807/50000000000000 : ℝ)^3523 := by
    have hnat : (1058818389 : ℕ)^4547*50000000000000^3523 ≤ 22002819575807^3523*2000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1058818389 2000000000 22002819575807 50000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2716601677/5000000000 : ℝ)^4547 ≤ (22751863176913/50000000000000 : ℝ)^3523 := by
    have hnat : (2716601677 : ℕ)^4547*50000000000000^3523 ≤ 22751863176913^3523*5000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2716601677 5000000000 22751863176913 50000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1743093003/10000000000 : ℝ)^4547 ≤ (524531724063/5000000000000 : ℝ)^3523 := by
    have hnat : (1743093003 : ℕ)^4547*5000000000000^3523 ≤ 524531724063^3523*10000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1743093003 10000000000 524531724063 5000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4547/1024 : ℝ)) 4547 3523 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1058818389/2000000000 : ℝ), (2716601677/5000000000 : ℝ), (-1743093003/10000000000 : ℝ)] ![(22002819575807/50000000000000 : ℝ), (22751863176913/50000000000000 : ℝ), (524531724063/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1058818389/2000000000 : ℝ)|^4547 ≤ (22002819575807/50000000000000 : ℝ)^3523
        have hw : |(1058818389/2000000000 : ℝ)|=(1058818389/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2716601677/5000000000 : ℝ)|^4547 ≤ (22751863176913/50000000000000 : ℝ)^3523
        have hw : |(2716601677/5000000000 : ℝ)|=(2716601677/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1743093003/10000000000 : ℝ)|^4547 ≤ (524531724063/5000000000000 : ℝ)^3523
        have hw : |(-1743093003/10000000000 : ℝ)|=(1743093003/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1525_s3_7 (p : ℝ) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4263558603/10000000000 : ℝ)*x 0 + (903434291/2000000000 : ℝ)*x 1 + (804430791/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4263558603/10000000000 : ℝ)^4547 ≤ (33278315022783/100000000000000 : ℝ)^3523 := by
    have hnat : (4263558603 : ℕ)^4547*100000000000000^3523 ≤ 33278315022783^3523*10000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4263558603 10000000000 33278315022783 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (903434291/2000000000 : ℝ)^4547 ≤ (35854991310921/100000000000000 : ℝ)^3523 := by
    have hnat : (903434291 : ℕ)^4547*100000000000000^3523 ≤ 35854991310921^3523*2000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      903434291 2000000000 35854991310921 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (804430791/2000000000 : ℝ)^4547 ≤ (30866693650561/100000000000000 : ℝ)^3523 := by
    have hnat : (804430791 : ℕ)^4547*100000000000000^3523 ≤ 30866693650561^3523*2000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      804430791 2000000000 30866693650561 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4547/1024 : ℝ)) 4547 3523 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4263558603/10000000000 : ℝ), (903434291/2000000000 : ℝ), (804430791/2000000000 : ℝ)] ![(33278315022783/100000000000000 : ℝ), (35854991310921/100000000000000 : ℝ), (30866693650561/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4263558603/10000000000 : ℝ)|^4547 ≤ (33278315022783/100000000000000 : ℝ)^3523
        have hw : |(4263558603/10000000000 : ℝ)|=(4263558603/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(903434291/2000000000 : ℝ)|^4547 ≤ (35854991310921/100000000000000 : ℝ)^3523
        have hw : |(903434291/2000000000 : ℝ)|=(903434291/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(804430791/2000000000 : ℝ)|^4547 ≤ (30866693650561/100000000000000 : ℝ)^3523
        have hw : |(804430791/2000000000 : ℝ)|=(804430791/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1525_s3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (164418641/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (15949/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10537/100000 : ℝ)*pair X i i ≤ pair X i h) :
    (10911/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (7771/50000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (15949/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (10537/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (15949/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (10537/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (15949/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (10537/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (15949/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (10537/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (15949/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (10537/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (15949/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (10537/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (10537/100000 : ℝ) ^ (4545/1024 : ℝ) ≤ (143615806924387/3125000000000000000 : ℝ) := by
    have hpowers : (10537/100000 : ℝ)^4545 ≤ (143615806924387/3125000000000000000 : ℝ)^1024 := by
      have hnat : (10537 : ℕ)^4545*3125000000000000000^1024 ≤ 143615806924387^1024*100000^4545 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10537 100000 143615806924387 3125000000000000000 4545 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (10537/100000 : ℝ)) (X := (143615806924387/3125000000000000000 : ℝ)) (by norm_num) (by norm_num) 4545 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (15949/100000 : ℝ) ^ (4545/1024 : ℝ) ≤ (28930180245564131/100000000000000000000 : ℝ) := by
    have hpowers : (15949/100000 : ℝ)^4545 ≤ (28930180245564131/100000000000000000000 : ℝ)^1024 := by
      have hnat : (15949 : ℕ)^4545*100000000000000000000^1024 ≤ 28930180245564131^1024*100000^4545 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        15949 100000 28930180245564131 100000000000000000000 4545 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (15949/100000 : ℝ)) (X := (28930180245564131/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4545 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (1562643615806924387/1562500000000000000 : ℝ) ≤ (5000103538728789/5000000000000000 : ℝ) ^ (4545/1024 : ℝ) := by
    have hpowers : (1562643615806924387/1562500000000000000 : ℝ)^1024 ≤ (5000103538728789/5000000000000000 : ℝ)^4545 := by
      have hnat : (1562643615806924387 : ℕ)^1024*5000000000000000^4545 ≤ 5000103538728789^4545*1562500000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1562643615806924387 1562500000000000000 5000103538728789 5000000000000000 1024 4545 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000103538728789/5000000000000000 : ℝ)) (X := (1562643615806924387/1562500000000000000 : ℝ)) (by norm_num) 4545 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (20006705177213428903/20000000000000000000 : ℝ) ≤ (1250094406078067/1250000000000000 : ℝ) ^ (4545/1024 : ℝ) := by
    have hpowers : (20006705177213428903/20000000000000000000 : ℝ)^1024 ≤ (1250094406078067/1250000000000000 : ℝ)^4545 := by
      have hnat : (20006705177213428903 : ℕ)^1024*1250000000000000^4545 ≤ 1250094406078067^4545*20000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        20006705177213428903 20000000000000000000 1250094406078067 1250000000000000 1024 4545 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1250094406078067/1250000000000000 : ℝ)) (X := (20006705177213428903/20000000000000000000 : ℝ)) (by norm_num) 4545 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (50028930180245564131/50000000000000000000 : ℝ) ≤ (5000651709895747/5000000000000000 : ℝ) ^ (4545/1024 : ℝ) := by
    have hpowers : (50028930180245564131/50000000000000000000 : ℝ)^1024 ≤ (5000651709895747/5000000000000000 : ℝ)^4545 := by
      have hnat : (50028930180245564131 : ℕ)^1024*5000000000000000^4545 ≤ 5000651709895747^4545*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50028930180245564131 50000000000000000000 5000651709895747 5000000000000000 1024 4545 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000651709895747/5000000000000000 : ℝ)) (X := (50028930180245564131/50000000000000000000 : ℝ)) (by norm_num) 4545 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(143615806924387/3125000000000000000 : ℝ) ≤ ((329936393561145971/330000000000000000 : ℝ)+2*(274085583479/270600000000000 : ℝ)*(10537/100000 : ℝ))^(4545/1024 : ℝ) := by
    rw [show (329936393561145971/330000000000000000 : ℝ)+2*(274085583479/270600000000000 : ℝ)*(10537/100000 : ℝ)=(5000103538728789/5000000000000000 : ℝ) by norm_num, show 1+2*(143615806924387/3125000000000000000 : ℝ)=(1562643615806924387/1562500000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(28930180245564131/100000000000000000000 : ℝ)+(143615806924387/3125000000000000000 : ℝ) ≤ ((329936393561145971/330000000000000000 : ℝ)+(274085583479/270600000000000 : ℝ)*((15949/100000 : ℝ)+(10537/100000 : ℝ)))^(4545/1024 : ℝ) := by
    rw [show (329936393561145971/330000000000000000 : ℝ)+(274085583479/270600000000000 : ℝ)*((15949/100000 : ℝ)+(10537/100000 : ℝ))=(1250094406078067/1250000000000000 : ℝ) by norm_num, show 1+(28930180245564131/100000000000000000000 : ℝ)+(143615806924387/3125000000000000000 : ℝ)=(20006705177213428903/20000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(28930180245564131/100000000000000000000 : ℝ) ≤ ((329936393561145971/330000000000000000 : ℝ)+2*(274085583479/270600000000000 : ℝ)*(15949/100000 : ℝ))^(4545/1024 : ℝ) := by
    rw [show (329936393561145971/330000000000000000 : ℝ)+2*(274085583479/270600000000000 : ℝ)*(15949/100000 : ℝ)=(5000651709895747/5000000000000000 : ℝ) by norm_num, show 1+2*(28930180245564131/100000000000000000000 : ℝ)=(50028930180245564131/50000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (329936393561145971/330000000000000000 : ℝ)*(X 1 0+X 2 0)+(274085583479/270600000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4545/1024 : ℝ)) (lo := (10537/100000 : ℝ)) (hi := (15949/100000 : ℝ)) (c := (329936393561145971/330000000000000000 : ℝ)) (alpha := (274085583479/270600000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (329936393561145971/330000000000000000 : ℝ)*(X 0 1+X 2 1)+(274085583479/270600000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4545/1024 : ℝ)) (lo := (10537/100000 : ℝ)) (hi := (15949/100000 : ℝ)) (c := (329936393561145971/330000000000000000 : ℝ)) (alpha := (274085583479/270600000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (329936393561145971/330000000000000000 : ℝ)*(X 0 2+X 1 2)+(274085583479/270600000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4545/1024 : ℝ)) (lo := (10537/100000 : ℝ)) (hi := (15949/100000 : ℝ)) (c := (329936393561145971/330000000000000000 : ℝ)) (alpha := (274085583479/270600000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-231069267/1250000000 : ℝ)*X 0 0+(2717184233/5000000000 : ℝ)*X 0 1+(651966047/1250000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1525_s3_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5351598951/10000000000 : ℝ)*X 1 0+(-1960568017/10000000000 : ℝ)*X 1 1+(208629131/400000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1525_s3_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((2675799537/5000000000 : ℝ)*X 2 0+(2607864069/5000000000 : ℝ)*X 2 1+(-980284017/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1525_s3_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((1065872133/2500000000 : ℝ)*X 0 0+(4019487491/10000000000 : ℝ)*X 0 1+(1129954473/2500000000 : ℝ)*X 0 2+(1065872133/2500000000 : ℝ)*X 1 0+(4019487491/10000000000 : ℝ)*X 1 1+(1129954473/2500000000 : ℝ)*X 1 2+(1065872133/2500000000 : ℝ)*X 2 0+(4019487491/10000000000 : ℝ)*X 2 1+(1129954473/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1525_s3_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-14788679/80000000 : ℝ)*X 0 0+(5216884749/10000000000 : ℝ)*X 0 1+(5433203271/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1525_s3_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((2647046007/5000000000 : ℝ)*X 1 0+(-1743093031/10000000000 : ℝ)*X 1 1+(1086640653/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1525_s3_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((1058818389/2000000000 : ℝ)*X 2 0+(2716601677/5000000000 : ℝ)*X 2 1+(-1743093003/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1525_s3_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4263558603/10000000000 : ℝ)*X 0 0+(903434291/2000000000 : ℝ)*X 0 1+(804430791/2000000000 : ℝ)*X 0 2+(4263558603/10000000000 : ℝ)*X 1 0+(903434291/2000000000 : ℝ)*X 1 1+(804430791/2000000000 : ℝ)*X 1 2+(4263558603/10000000000 : ℝ)*X 2 0+(903434291/2000000000 : ℝ)*X 2 1+(804430791/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1525_s3_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (673395295743938400094703/125000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (210403679/25000000000000 : ℝ)*(base19) + (81401857/10000000000000 : ℝ)*(base23) + (71025447/100000000000000 : ℝ)*(lower2) + (63591201/50000000000000 : ℝ)*(upper3) + (30140223/100000000000000 : ℝ)*(upper5) + (821554890326423/25000000000000 : ℝ)*(major0) + (821554890326423/25000000000000 : ℝ)*(major1) + (821554890326423/25000000000000 : ℝ)*(major2) + (114343450501303/2500000000000 : ℝ)*(sp0) + (4573747720991567/100000000000000 : ℝ)*(sp1) + (2286873874293857/50000000000000 : ℝ)*(sp2) + (999341976224271/50000000000000 : ℝ)*(sp3) + (10542554163/100000000000000 : ℝ)*(sp4) + (803498059/12500000000000 : ℝ)*(sp7) + (999345190216507/50000000000000 : ℝ)*(f.failure) + (4573748562606283/100000000000000 : ℝ)*(f.sum) + (18175189291/15000000000000000000000000 : ℝ)*base66 + (2315746119444703/750000000000000000000000000000 : ℝ)*base67 + (1951215101555297/750000000000000000000000000000 : ℝ)*base70 + (2909268903444703/750000000000000000000000000000 : ℝ)*base71 + (27223177289/15000000000000000000000000 : ℝ)*base73 + (5438139575555297/750000000000000000000000000000 : ℝ)*base76 + (7900579060805297/750000000000000000000000000000 : ℝ)*base78 + (8638220274305297/750000000000000000000000000000 : ℝ)*base80 + (46192760857/7500000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base87 + (23293013/5000000000000000000000 : ℝ)*base90 + (23293013/5000000000000000000000 : ℝ)*base92 + (23293013/5000000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (101303949985259432250795427/22550000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (19960919/3125000000000 : ℝ)*(base19) + (305727761/50000000000000 : ℝ)*(base23) + (175521/195312500000 : ℝ)*(upper3) + (5550551/50000000000000 : ℝ)*(lower4) + (4701579/6250000000000 : ℝ)*(upper5) + (332147124236419/10000000000000 : ℝ)*(major0) + (332147124236419/10000000000000 : ℝ)*(major1) + (332147124236419/10000000000000 : ℝ)*(major2) + (9153394219/100000000000000 : ℝ)*(sp1) + (10256993913/100000000000000 : ℝ)*(sp2) + (72231433706717/1562500000000 : ℝ)*(sp4) + (4622801965086261/100000000000000 : ℝ)*(sp5) + (4622800888780453/100000000000000 : ℝ)*(sp6) + (2020130577751333/100000000000000 : ℝ)*(sp7) + (2020130577751333/100000000000000 : ℝ)*(f.failure) + (72231433706717/1562500000000 : ℝ)*(f.sum) + (2349266510827/676500000000000000000000000 : ℝ)*base65 + (1821096737942018191/135300000000000000000000000000000 : ℝ)*base68 + (751098070212818191/135300000000000000000000000000000 : ℝ)*base70 + (188401072995518191/135300000000000000000000000000000 : ℝ)*base72 + (259095875047/84562500000000000000000000 : ℝ)*base74 + (1312744706605418191/135300000000000000000000000000000 : ℝ)*base76 + (494734306852718191/135300000000000000000000000000000 : ℝ)*base78 + (244024411455218191/135300000000000000000000000000000 : ℝ)*base80 + (3544620581041/1353000000000000000000000000 : ℝ)*base82 + (7798453/10000000000000000000000 : ℝ)*base89 + (7798453/10000000000000000000000 : ℝ)*base91 + (7798453/10000000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1525_s3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (164418641/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (15949/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10537/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (10911/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (7771/50000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1525_s3 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1525_s4_0 (p : ℝ) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-924466347/5000000000 : ℝ)*x 0 + (2715936619/5000000000 : ℝ)*x 1 + (652246653/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (924466347/5000000000 : ℝ)^4547 ≤ (2263984150691/20000000000000 : ℝ)^3523 := by
    have hnat : (924466347 : ℕ)^4547*20000000000000^3523 ≤ 2263984150691^3523*5000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      924466347 5000000000 2263984150691 20000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2715936619/5000000000 : ℝ)^4547 ≤ (45489349052377/100000000000000 : ℝ)^3523 := by
    have hnat : (2715936619 : ℕ)^4547*100000000000000^3523 ≤ 45489349052377^3523*5000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2715936619 5000000000 45489349052377 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (652246653/1250000000 : ℝ)^4547 ≤ (43190730183617/100000000000000 : ℝ)^3523 := by
    have hnat : (652246653 : ℕ)^4547*100000000000000^3523 ≤ 43190730183617^3523*1250000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      652246653 1250000000 43190730183617 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4547/1024 : ℝ)) 4547 3523 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-924466347/5000000000 : ℝ), (2715936619/5000000000 : ℝ), (652246653/1250000000 : ℝ)] ![(2263984150691/20000000000000 : ℝ), (45489349052377/100000000000000 : ℝ), (43190730183617/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-924466347/5000000000 : ℝ)|^4547 ≤ (2263984150691/20000000000000 : ℝ)^3523
        have hw : |(-924466347/5000000000 : ℝ)|=(924466347/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2715936619/5000000000 : ℝ)|^4547 ≤ (45489349052377/100000000000000 : ℝ)^3523
        have hw : |(2715936619/5000000000 : ℝ)|=(2715936619/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(652246653/1250000000 : ℝ)|^4547 ≤ (43190730183617/100000000000000 : ℝ)^3523
        have hw : |(652246653/1250000000 : ℝ)|=(652246653/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1525_s4_1 (p : ℝ) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5350943821/10000000000 : ℝ)*x 0 + (-97923067/500000000 : ℝ)*x 1 + (652246641/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5350943821/10000000000 : ℝ)^4547 ≤ (11154127540467/25000000000000 : ℝ)^3523 := by
    have hnat : (5350943821 : ℕ)^4547*25000000000000^3523 ≤ 11154127540467^3523*10000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5350943821 10000000000 11154127540467 25000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (97923067/500000000 : ℝ)^4547 ≤ (12192760665133/100000000000000 : ℝ)^3523 := by
    have hnat : (97923067 : ℕ)^4547*100000000000000^3523 ≤ 12192760665133^3523*500000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      97923067 500000000 12192760665133 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (652246641/1250000000 : ℝ)^4547 ≤ (4319072915803/10000000000000 : ℝ)^3523 := by
    have hnat : (652246641 : ℕ)^4547*10000000000000^3523 ≤ 4319072915803^3523*1250000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      652246641 1250000000 4319072915803 10000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4547/1024 : ℝ)) 4547 3523 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5350943821/10000000000 : ℝ), (-97923067/500000000 : ℝ), (652246641/1250000000 : ℝ)] ![(11154127540467/25000000000000 : ℝ), (12192760665133/100000000000000 : ℝ), (4319072915803/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5350943821/10000000000 : ℝ)|^4547 ≤ (11154127540467/25000000000000 : ℝ)^3523
        have hw : |(5350943821/10000000000 : ℝ)|=(5350943821/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-97923067/500000000 : ℝ)|^4547 ≤ (12192760665133/100000000000000 : ℝ)^3523
        have hw : |(-97923067/500000000 : ℝ)|=(97923067/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(652246641/1250000000 : ℝ)|^4547 ≤ (4319072915803/10000000000000 : ℝ)^3523
        have hw : |(652246641/1250000000 : ℝ)|=(652246641/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1525_s4_2 (p : ℝ) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2675471831/5000000000 : ℝ)*x 0 + (2608986777/5000000000 : ℝ)*x 1 + (-979230493/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2675471831/5000000000 : ℝ)^4547 ≤ (44616508450771/100000000000000 : ℝ)^3523 := by
    have hnat : (2675471831 : ℕ)^4547*100000000000000^3523 ≤ 44616508450771^3523*5000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2675471831 5000000000 44616508450771 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2608986777/5000000000 : ℝ)^4547 ≤ (4319073370907/10000000000000 : ℝ)^3523 := by
    have hnat : (2608986777 : ℕ)^4547*10000000000000^3523 ≤ 4319073370907^3523*5000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2608986777 5000000000 4319073370907 10000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (979230493/5000000000 : ℝ)^4547 ≤ (2438551564131/20000000000000 : ℝ)^3523 := by
    have hnat : (979230493 : ℕ)^4547*20000000000000^3523 ≤ 2438551564131^3523*5000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      979230493 5000000000 2438551564131 20000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4547/1024 : ℝ)) 4547 3523 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2675471831/5000000000 : ℝ), (2608986777/5000000000 : ℝ), (-979230493/5000000000 : ℝ)] ![(44616508450771/100000000000000 : ℝ), (4319073370907/10000000000000 : ℝ), (2438551564131/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2675471831/5000000000 : ℝ)|^4547 ≤ (44616508450771/100000000000000 : ℝ)^3523
        have hw : |(2675471831/5000000000 : ℝ)|=(2675471831/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2608986777/5000000000 : ℝ)|^4547 ≤ (4319073370907/10000000000000 : ℝ)^3523
        have hw : |(2608986777/5000000000 : ℝ)|=(2608986777/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-979230493/5000000000 : ℝ)|^4547 ≤ (2438551564131/20000000000000 : ℝ)^3523
        have hw : |(-979230493/5000000000 : ℝ)|=(979230493/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1525_s4_3 (p : ℝ) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (426372527/1000000000 : ℝ)*x 0 + (4024884599/10000000000 : ℝ)*x 1 + (4514366991/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (426372527/1000000000 : ℝ)^4547 ≤ (33279994033577/100000000000000 : ℝ)^3523 := by
    have hnat : (426372527 : ℕ)^4547*100000000000000^3523 ≤ 33279994033577^3523*1000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      426372527 1000000000 33279994033577 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4024884599/10000000000 : ℝ)^4547 ≤ (1544687133909/5000000000000 : ℝ)^3523 := by
    have hnat : (4024884599 : ℕ)^4547*5000000000000^3523 ≤ 1544687133909^3523*10000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4024884599 10000000000 1544687133909 5000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4514366991/10000000000 : ℝ)^4547 ≤ (17913131634229/50000000000000 : ℝ)^3523 := by
    have hnat : (4514366991 : ℕ)^4547*50000000000000^3523 ≤ 17913131634229^3523*10000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4514366991 10000000000 17913131634229 50000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4547/1024 : ℝ)) 4547 3523 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(426372527/1000000000 : ℝ), (4024884599/10000000000 : ℝ), (4514366991/10000000000 : ℝ)] ![(33279994033577/100000000000000 : ℝ), (1544687133909/5000000000000 : ℝ), (17913131634229/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(426372527/1000000000 : ℝ)|^4547 ≤ (33279994033577/100000000000000 : ℝ)^3523
        have hw : |(426372527/1000000000 : ℝ)|=(426372527/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4024884599/10000000000 : ℝ)|^4547 ≤ (1544687133909/5000000000000 : ℝ)^3523
        have hw : |(4024884599/10000000000 : ℝ)|=(4024884599/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4514366991/10000000000 : ℝ)|^4547 ≤ (17913131634229/50000000000000 : ℝ)^3523
        have hw : |(4514366991/10000000000 : ℝ)|=(4514366991/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1525_s4_4 (p : ℝ) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-1848961631/10000000000 : ℝ)*x 0 + (5219080339/10000000000 : ℝ)*x 1 + (2715378877/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1848961631/10000000000 : ℝ)^4547 ≤ (1132014941287/10000000000000 : ℝ)^3523 := by
    have hnat : (1848961631 : ℕ)^4547*10000000000000^3523 ≤ 1132014941287^3523*10000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1848961631 10000000000 1132014941287 10000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5219080339/10000000000 : ℝ)^4547 ≤ (43202558069801/100000000000000 : ℝ)^3523 := by
    have hnat : (5219080339 : ℕ)^4547*100000000000000^3523 ≤ 43202558069801^3523*10000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5219080339 10000000000 43202558069801 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2715378877/5000000000 : ℝ)^4547 ≤ (45477292509643/100000000000000 : ℝ)^3523 := by
    have hnat : (2715378877 : ℕ)^4547*100000000000000^3523 ≤ 45477292509643^3523*5000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2715378877 5000000000 45477292509643 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4547/1024 : ℝ)) 4547 3523 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1848961631/10000000000 : ℝ), (5219080339/10000000000 : ℝ), (2715378877/5000000000 : ℝ)] ![(1132014941287/10000000000000 : ℝ), (43202558069801/100000000000000 : ℝ), (45477292509643/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1848961631/10000000000 : ℝ)|^4547 ≤ (1132014941287/10000000000000 : ℝ)^3523
        have hw : |(-1848961631/10000000000 : ℝ)|=(1848961631/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5219080339/10000000000 : ℝ)|^4547 ≤ (43202558069801/100000000000000 : ℝ)^3523
        have hw : |(5219080339/10000000000 : ℝ)|=(5219080339/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2715378877/5000000000 : ℝ)|^4547 ≤ (45477292509643/100000000000000 : ℝ)^3523
        have hw : |(2715378877/5000000000 : ℝ)|=(2715378877/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1525_s4_5 (p : ℝ) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (264734241/500000000 : ℝ)*x 0 + (-872838303/5000000000 : ℝ)*x 1 + (1357689443/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (264734241/500000000 : ℝ)^4547 ≤ (1100299994261/2500000000000 : ℝ)^3523 := by
    have hnat : (264734241 : ℕ)^4547*2500000000000^3523 ≤ 1100299994261^3523*500000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      264734241 500000000 1100299994261 2500000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (872838303/5000000000 : ℝ)^4547 ≤ (2102141500969/20000000000000 : ℝ)^3523 := by
    have hnat : (872838303 : ℕ)^4547*20000000000000^3523 ≤ 2102141500969^3523*5000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      872838303 5000000000 2102141500969 20000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1357689443/2500000000 : ℝ)^4547 ≤ (45477292704187/100000000000000 : ℝ)^3523 := by
    have hnat : (1357689443 : ℕ)^4547*100000000000000^3523 ≤ 45477292704187^3523*2500000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1357689443 2500000000 45477292704187 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4547/1024 : ℝ)) 4547 3523 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(264734241/500000000 : ℝ), (-872838303/5000000000 : ℝ), (1357689443/2500000000 : ℝ)] ![(1100299994261/2500000000000 : ℝ), (2102141500969/20000000000000 : ℝ), (45477292704187/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(264734241/500000000 : ℝ)|^4547 ≤ (1100299994261/2500000000000 : ℝ)^3523
        have hw : |(264734241/500000000 : ℝ)|=(264734241/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-872838303/5000000000 : ℝ)|^4547 ≤ (2102141500969/20000000000000 : ℝ)^3523
        have hw : |(-872838303/5000000000 : ℝ)|=(872838303/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1357689443/2500000000 : ℝ)|^4547 ≤ (45477292704187/100000000000000 : ℝ)^3523
        have hw : |(1357689443/2500000000 : ℝ)|=(1357689443/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1525_s4_6 (p : ℝ) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2647342377/5000000000 : ℝ)*x 0 + (271537889/500000000 : ℝ)*x 1 + (-1745676687/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2647342377/5000000000 : ℝ)^4547 ≤ (2750749941397/6250000000000 : ℝ)^3523 := by
    have hnat : (2647342377 : ℕ)^4547*6250000000000^3523 ≤ 2750749941397^3523*5000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2647342377 5000000000 2750749941397 6250000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (271537889/500000000 : ℝ)^4547 ≤ (11369323197663/25000000000000 : ℝ)^3523 := by
    have hnat : (271537889 : ℕ)^4547*25000000000000^3523 ≤ 11369323197663^3523*500000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      271537889 500000000 11369323197663 25000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1745676687/10000000000 : ℝ)^4547 ≤ (10510708134301/100000000000000 : ℝ)^3523 := by
    have hnat : (1745676687 : ℕ)^4547*100000000000000^3523 ≤ 10510708134301^3523*10000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1745676687 10000000000 10510708134301 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4547/1024 : ℝ)) 4547 3523 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2647342377/5000000000 : ℝ), (271537889/500000000 : ℝ), (-1745676687/10000000000 : ℝ)] ![(2750749941397/6250000000000 : ℝ), (11369323197663/25000000000000 : ℝ), (10510708134301/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2647342377/5000000000 : ℝ)|^4547 ≤ (2750749941397/6250000000000 : ℝ)^3523
        have hw : |(2647342377/5000000000 : ℝ)|=(2647342377/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(271537889/500000000 : ℝ)|^4547 ≤ (11369323197663/25000000000000 : ℝ)^3523
        have hw : |(271537889/500000000 : ℝ)|=(271537889/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1745676687/10000000000 : ℝ)|^4547 ≤ (10510708134301/100000000000000 : ℝ)^3523
        have hw : |(-1745676687/10000000000 : ℝ)|=(1745676687/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1525_s4_7 (p : ℝ) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2131895643/5000000000 : ℝ)*x 0 + (4511833457/10000000000 : ℝ)*x 1 + (2013718247/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2131895643/5000000000 : ℝ)^4547 ≤ (33280659086981/100000000000000 : ℝ)^3523 := by
    have hnat : (2131895643 : ℕ)^4547*100000000000000^3523 ≤ 33280659086981^3523*5000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2131895643 5000000000 33280659086981 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4511833457/10000000000 : ℝ)^4547 ≤ (35800315006649/100000000000000 : ℝ)^3523 := by
    have hnat : (4511833457 : ℕ)^4547*100000000000000^3523 ≤ 35800315006649^3523*10000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4511833457 10000000000 35800315006649 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2013718247/5000000000 : ℝ)^4547 ≤ (30919025888291/100000000000000 : ℝ)^3523 := by
    have hnat : (2013718247 : ℕ)^4547*100000000000000^3523 ≤ 30919025888291^3523*5000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2013718247 5000000000 30919025888291 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4547/1024 : ℝ)) 4547 3523 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2131895643/5000000000 : ℝ), (4511833457/10000000000 : ℝ), (2013718247/5000000000 : ℝ)] ![(33280659086981/100000000000000 : ℝ), (35800315006649/100000000000000 : ℝ), (30919025888291/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2131895643/5000000000 : ℝ)|^4547 ≤ (33280659086981/100000000000000 : ℝ)^3523
        have hw : |(2131895643/5000000000 : ℝ)|=(2131895643/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4511833457/10000000000 : ℝ)|^4547 ≤ (35800315006649/100000000000000 : ℝ)^3523
        have hw : |(4511833457/10000000000 : ℝ)|=(4511833457/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2013718247/5000000000 : ℝ)|^4547 ≤ (30919025888291/100000000000000 : ℝ)^3523
        have hw : |(2013718247/5000000000 : ℝ)|=(2013718247/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1525_s4 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (164418641/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7771/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10911/100000 : ℝ)*pair X i i ≤ pair X i h) :
    (10959/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (1549/10000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (7771/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (10911/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (7771/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (10911/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (7771/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (10911/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (7771/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (10911/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (7771/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (10911/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (7771/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (10911/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (10911/100000 : ℝ) ^ (4545/1024 : ℝ) ≤ (2682590518071951/50000000000000000000 : ℝ) := by
    have hpowers : (10911/100000 : ℝ)^4545 ≤ (2682590518071951/50000000000000000000 : ℝ)^1024 := by
      have hnat : (10911 : ℕ)^4545*50000000000000000000^1024 ≤ 2682590518071951^1024*100000^4545 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10911 100000 2682590518071951 50000000000000000000 4545 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (10911/100000 : ℝ)) (X := (2682590518071951/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4545 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (7771/50000 : ℝ) ^ (4545/1024 : ℝ) ≤ (1289710838446013/5000000000000000000 : ℝ) := by
    have hpowers : (7771/50000 : ℝ)^4545 ≤ (1289710838446013/5000000000000000000 : ℝ)^1024 := by
      have hnat : (7771 : ℕ)^4545*5000000000000000000^1024 ≤ 1289710838446013^1024*50000^4545 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        7771 50000 1289710838446013 5000000000000000000 4545 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (7771/50000 : ℝ)) (X := (1289710838446013/5000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4545 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (25002682590518071951/25000000000000000000 : ℝ) ≤ (10000241747724779/10000000000000000 : ℝ) ^ (4545/1024 : ℝ) := by
    have hpowers : (25002682590518071951/25000000000000000000 : ℝ)^1024 ≤ (10000241747724779/10000000000000000 : ℝ)^4545 := by
      have hnat : (25002682590518071951 : ℕ)^1024*10000000000000000^4545 ≤ 10000241747724779^4545*25000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25002682590518071951 25000000000000000000 10000241747724779 10000000000000000 1024 4545 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000241747724779/10000000000000000 : ℝ)) (X := (25002682590518071951/25000000000000000000 : ℝ)) (by norm_num) 4545 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (50015579698902532081/50000000000000000000 : ℝ) ≤ (10000701944400501/10000000000000000 : ℝ) ^ (4545/1024 : ℝ) := by
    have hpowers : (50015579698902532081/50000000000000000000 : ℝ)^1024 ≤ (10000701944400501/10000000000000000 : ℝ)^4545 := by
      have hnat : (50015579698902532081 : ℕ)^1024*10000000000000000^4545 ≤ 10000701944400501^4545*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50015579698902532081 50000000000000000000 10000701944400501 10000000000000000 1024 4545 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000701944400501/10000000000000000 : ℝ)) (X := (50015579698902532081/50000000000000000000 : ℝ)) (by norm_num) 4545 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (2501289710838446013/2500000000000000000 : ℝ) ≤ (10001162141076223/10000000000000000 : ℝ) ^ (4545/1024 : ℝ) := by
    have hpowers : (2501289710838446013/2500000000000000000 : ℝ)^1024 ≤ (10001162141076223/10000000000000000 : ℝ)^4545 := by
      have hnat : (2501289710838446013 : ℕ)^1024*10000000000000000^4545 ≤ 10001162141076223^4545*2500000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2501289710838446013 2500000000000000000 10001162141076223 10000000000000000 1024 4545 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001162141076223/10000000000000000 : ℝ)) (X := (2501289710838446013/2500000000000000000 : ℝ)) (by norm_num) 4545 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(2682590518071951/50000000000000000000 : ℝ) ≤ ((9260215424371169213/9262000000000000000 : ℝ)+2*(230098337861/231550000000000 : ℝ)*(10911/100000 : ℝ))^(4545/1024 : ℝ) := by
    rw [show (9260215424371169213/9262000000000000000 : ℝ)+2*(230098337861/231550000000000 : ℝ)*(10911/100000 : ℝ)=(10000241747724779/10000000000000000 : ℝ) by norm_num, show 1+2*(2682590518071951/50000000000000000000 : ℝ)=(25002682590518071951/25000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(1289710838446013/5000000000000000000 : ℝ)+(2682590518071951/50000000000000000000 : ℝ) ≤ ((9260215424371169213/9262000000000000000 : ℝ)+(230098337861/231550000000000 : ℝ)*((7771/50000 : ℝ)+(10911/100000 : ℝ)))^(4545/1024 : ℝ) := by
    rw [show (9260215424371169213/9262000000000000000 : ℝ)+(230098337861/231550000000000 : ℝ)*((7771/50000 : ℝ)+(10911/100000 : ℝ))=(10000701944400501/10000000000000000 : ℝ) by norm_num, show 1+(1289710838446013/5000000000000000000 : ℝ)+(2682590518071951/50000000000000000000 : ℝ)=(50015579698902532081/50000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(1289710838446013/5000000000000000000 : ℝ) ≤ ((9260215424371169213/9262000000000000000 : ℝ)+2*(230098337861/231550000000000 : ℝ)*(7771/50000 : ℝ))^(4545/1024 : ℝ) := by
    rw [show (9260215424371169213/9262000000000000000 : ℝ)+2*(230098337861/231550000000000 : ℝ)*(7771/50000 : ℝ)=(10001162141076223/10000000000000000 : ℝ) by norm_num, show 1+2*(1289710838446013/5000000000000000000 : ℝ)=(2501289710838446013/2500000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (9260215424371169213/9262000000000000000 : ℝ)*(X 1 0+X 2 0)+(230098337861/231550000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4545/1024 : ℝ)) (lo := (10911/100000 : ℝ)) (hi := (7771/50000 : ℝ)) (c := (9260215424371169213/9262000000000000000 : ℝ)) (alpha := (230098337861/231550000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (9260215424371169213/9262000000000000000 : ℝ)*(X 0 1+X 2 1)+(230098337861/231550000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4545/1024 : ℝ)) (lo := (10911/100000 : ℝ)) (hi := (7771/50000 : ℝ)) (c := (9260215424371169213/9262000000000000000 : ℝ)) (alpha := (230098337861/231550000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (9260215424371169213/9262000000000000000 : ℝ)*(X 0 2+X 1 2)+(230098337861/231550000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4545/1024 : ℝ)) (lo := (10911/100000 : ℝ)) (hi := (7771/50000 : ℝ)) (c := (9260215424371169213/9262000000000000000 : ℝ)) (alpha := (230098337861/231550000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-924466347/5000000000 : ℝ)*X 0 0+(2715936619/5000000000 : ℝ)*X 0 1+(652246653/1250000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1525_s4_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5350943821/10000000000 : ℝ)*X 1 0+(-97923067/500000000 : ℝ)*X 1 1+(652246641/1250000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1525_s4_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((2675471831/5000000000 : ℝ)*X 2 0+(2608986777/5000000000 : ℝ)*X 2 1+(-979230493/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1525_s4_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((426372527/1000000000 : ℝ)*X 0 0+(4024884599/10000000000 : ℝ)*X 0 1+(4514366991/10000000000 : ℝ)*X 0 2+(426372527/1000000000 : ℝ)*X 1 0+(4024884599/10000000000 : ℝ)*X 1 1+(4514366991/10000000000 : ℝ)*X 1 2+(426372527/1000000000 : ℝ)*X 2 0+(4024884599/10000000000 : ℝ)*X 2 1+(4514366991/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1525_s4_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-1848961631/10000000000 : ℝ)*X 0 0+(5219080339/10000000000 : ℝ)*X 0 1+(2715378877/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1525_s4_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((264734241/500000000 : ℝ)*X 1 0+(-872838303/5000000000 : ℝ)*X 1 1+(1357689443/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1525_s4_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((2647342377/5000000000 : ℝ)*X 2 0+(271537889/500000000 : ℝ)*X 2 1+(-1745676687/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1525_s4_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((2131895643/5000000000 : ℝ)*X 0 0+(4511833457/10000000000 : ℝ)*X 0 1+(2013718247/5000000000 : ℝ)*X 0 2+(2131895643/5000000000 : ℝ)*X 1 0+(4511833457/10000000000 : ℝ)*X 1 1+(2013718247/5000000000 : ℝ)*X 1 2+(2131895643/5000000000 : ℝ)*X 2 0+(4511833457/10000000000 : ℝ)*X 2 1+(2013718247/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1525_s4_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (1781295579540082508071214379/231550000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (367414617/50000000000000 : ℝ)*(base19) + (381261351/100000000000000 : ℝ)*(base23) + (62271337/50000000000000 : ℝ)*(lower2) + (39466711/50000000000000 : ℝ)*(upper5) + (1679523550334339/50000000000000 : ℝ)*(major0) + (1679523550334339/50000000000000 : ℝ)*(major1) + (1679523550334339/50000000000000 : ℝ)*(major2) + (584386683817579/12500000000000 : ℝ)*(sp0) + (935021428143831/20000000000000 : ℝ)*(sp1) + (467510921573999/10000000000000 : ℝ)*(sp2) + (2042979550249709/100000000000000 : ℝ)*(sp3) + (16126460709/100000000000000 : ℝ)*(sp4) + (1721452953/100000000000000 : ℝ)*(sp5) + (2398827817/50000000000000 : ℝ)*(sp7) + (2042984347905343/100000000000000 : ℝ)*(f.failure) + (4675109597001341/100000000000000 : ℝ)*(f.sum) + (56451673015631/23155000000000000000000000000 : ℝ)*base65 + (3739402458581065207/463100000000000000000000000000000 : ℝ)*base67 + (2228213254404765207/463100000000000000000000000000000 : ℝ)*base69 + (2751827226054765207/463100000000000000000000000000000 : ℝ)*base71 + (2356488634811/23155000000000000000000000000 : ℝ)*base73 + (6322392161961434793/463100000000000000000000000000000 : ℝ)*base76 + (6644840946293265207/463100000000000000000000000000000 : ℝ)*base77 + (2748590425047234793/463100000000000000000000000000000 : ℝ)*base80 + (29196850845891/23155000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base85 + (107301137/10000000000000000000000 : ℝ)*base90 + (107301137/10000000000000000000000 : ℝ)*base92 + (107301137/10000000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (10217487360854513357846967/1852400000000000000000000000000 : ℝ) := by norm_num
    linear_combination (695897417/100000000000000 : ℝ)*(base19) + (38762991/5000000000000 : ℝ)*(base23) + (50855659/50000000000000 : ℝ)*(upper3) + (14023123/20000000000000 : ℝ)*(lower4) + (83540191/100000000000000 : ℝ)*(upper5) + (13577179389749/400000000000 : ℝ)*(major0) + (13577179389749/400000000000 : ℝ)*(major1) + (13577179389749/400000000000 : ℝ)*(major2) + (10563007099/100000000000000 : ℝ)*(sp1) + (2222232899/20000000000000 : ℝ)*(sp2) + (944833471727911/20000000000000 : ℝ)*(sp4) + (4724156099735039/100000000000000 : ℝ)*(sp5) + (4724155472215239/100000000000000 : ℝ)*(sp6) + (206442215237459/10000000000000 : ℝ)*(sp7) + (206442215237459/10000000000000 : ℝ)*(f.failure) + (944833471727911/20000000000000 : ℝ)*(f.sum) + (2535329252663/926200000000000000000000000 : ℝ)*base65 + (28547767284137537/3704800000000000000000000000000 : ℝ)*base67 + (1151956245893537/3704800000000000000000000000000 : ℝ)*base69 + (7700304839062337/3704800000000000000000000000000 : ℝ)*base71 + (1149004978971/1157750000000000000000000000 : ℝ)*base73 + (32873012122205537/3704800000000000000000000000000 : ℝ)*base75 + (30259374284704737/3704800000000000000000000000000 : ℝ)*base77 + (32995877961213537/3704800000000000000000000000000 : ℝ)*base79 + (3874796245407/4631000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base88 + (1073219/1000000000000000000000 : ℝ)*base89 + (1073219/1000000000000000000000 : ℝ)*base91 + (1073219/1000000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1525_s4 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (164418641/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7771/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10911/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (10959/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (1549/10000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1525_s4 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1525_s5_0 (p : ℝ) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-924488761/5000000000 : ℝ)*x 0 + (543157957/1000000000 : ℝ)*x 1 + (5218237179/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (924488761/5000000000 : ℝ)^4547 ≤ (11320274983577/100000000000000 : ℝ)^3523 := by
    have hnat : (924488761 : ℕ)^4547*100000000000000^3523 ≤ 11320274983577^3523*5000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      924488761 5000000000 11320274983577 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (543157957/1000000000 : ℝ)^4547 ≤ (11371543728931/25000000000000 : ℝ)^3523 := by
    have hnat : (543157957 : ℕ)^4547*25000000000000^3523 ≤ 11371543728931^3523*1000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      543157957 1000000000 11371543728931 25000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5218237179/10000000000 : ℝ)^4547 ≤ (8638710017229/20000000000000 : ℝ)^3523 := by
    have hnat : (5218237179 : ℕ)^4547*20000000000000^3523 ≤ 8638710017229^3523*10000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5218237179 10000000000 8638710017229 20000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4547/1024 : ℝ)) 4547 3523 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-924488761/5000000000 : ℝ), (543157957/1000000000 : ℝ), (5218237179/10000000000 : ℝ)] ![(11320274983577/100000000000000 : ℝ), (11371543728931/25000000000000 : ℝ), (8638710017229/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-924488761/5000000000 : ℝ)|^4547 ≤ (11320274983577/100000000000000 : ℝ)^3523
        have hw : |(-924488761/5000000000 : ℝ)|=(924488761/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(543157957/1000000000 : ℝ)|^4547 ≤ (11371543728931/25000000000000 : ℝ)^3523
        have hw : |(543157957/1000000000 : ℝ)|=(543157957/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5218237179/10000000000 : ℝ)|^4547 ≤ (8638710017229/20000000000000 : ℝ)^3523
        have hw : |(5218237179/10000000000 : ℝ)|=(5218237179/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1525_s5_1 (p : ℝ) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5350866909/10000000000 : ℝ)*x 0 + (-979106699/5000000000 : ℝ)*x 1 + (2609118543/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5350866909/10000000000 : ℝ)^4547 ≤ (22307841233069/50000000000000 : ℝ)^3523 := by
    have hnat : (5350866909 : ℕ)^4547*50000000000000^3523 ≤ 22307841233069^3523*10000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5350866909 10000000000 22307841233069 50000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (979106699/5000000000 : ℝ)^4547 ≤ (6095384213001/50000000000000 : ℝ)^3523 := by
    have hnat : (979106699 : ℕ)^4547*50000000000000^3523 ≤ 6095384213001^3523*5000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      979106699 5000000000 6095384213001 50000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2609118543/5000000000 : ℝ)^4547 ≤ (21596774546297/50000000000000 : ℝ)^3523 := by
    have hnat : (2609118543 : ℕ)^4547*50000000000000^3523 ≤ 21596774546297^3523*5000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2609118543 5000000000 21596774546297 50000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4547/1024 : ℝ)) 4547 3523 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5350866909/10000000000 : ℝ), (-979106699/5000000000 : ℝ), (2609118543/5000000000 : ℝ)] ![(22307841233069/50000000000000 : ℝ), (6095384213001/50000000000000 : ℝ), (21596774546297/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5350866909/10000000000 : ℝ)|^4547 ≤ (22307841233069/50000000000000 : ℝ)^3523
        have hw : |(5350866909/10000000000 : ℝ)|=(5350866909/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-979106699/5000000000 : ℝ)|^4547 ≤ (6095384213001/50000000000000 : ℝ)^3523
        have hw : |(-979106699/5000000000 : ℝ)|=(979106699/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2609118543/5000000000 : ℝ)|^4547 ≤ (21596774546297/50000000000000 : ℝ)^3523
        have hw : |(2609118543/5000000000 : ℝ)|=(2609118543/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1525_s5_2 (p : ℝ) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5350866839/10000000000 : ℝ)*x 0 + (1304559317/2500000000 : ℝ)*x 1 + (-1958213251/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5350866839/10000000000 : ℝ)^4547 ≤ (11153920428207/25000000000000 : ℝ)^3523 := by
    have hnat : (5350866839 : ℕ)^4547*25000000000000^3523 ≤ 11153920428207^3523*10000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5350866839 10000000000 11153920428207 25000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1304559317/2500000000 : ℝ)^4547 ≤ (43193551036963/100000000000000 : ℝ)^3523 := by
    have hnat : (1304559317 : ℕ)^4547*100000000000000^3523 ≤ 43193551036963^3523*2500000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1304559317 2500000000 43193551036963 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1958213251/10000000000 : ℝ)^4547 ≤ (190480738201/1562500000000 : ℝ)^3523 := by
    have hnat : (1958213251 : ℕ)^4547*1562500000000^3523 ≤ 190480738201^3523*10000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1958213251 10000000000 190480738201 1562500000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4547/1024 : ℝ)) 4547 3523 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5350866839/10000000000 : ℝ), (1304559317/2500000000 : ℝ), (-1958213251/10000000000 : ℝ)] ![(11153920428207/25000000000000 : ℝ), (43193551036963/100000000000000 : ℝ), (190480738201/1562500000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5350866839/10000000000 : ℝ)|^4547 ≤ (11153920428207/25000000000000 : ℝ)^3523
        have hw : |(5350866839/10000000000 : ℝ)|=(5350866839/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1304559317/2500000000 : ℝ)|^4547 ≤ (43193551036963/100000000000000 : ℝ)^3523
        have hw : |(1304559317/2500000000 : ℝ)|=(1304559317/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1958213251/10000000000 : ℝ)|^4547 ≤ (190480738201/1562500000000 : ℝ)^3523
        have hw : |(-1958213251/10000000000 : ℝ)|=(1958213251/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1525_s5_3 (p : ℝ) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2131876729/5000000000 : ℝ)*x 0 + (4025518967/10000000000 : ℝ)*x 1 + (902745137/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2131876729/5000000000 : ℝ)^4547 ≤ (33280278002633/100000000000000 : ℝ)^3523 := by
    have hnat : (2131876729 : ℕ)^4547*100000000000000^3523 ≤ 33280278002633^3523*5000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2131876729 5000000000 33280278002633 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4025518967/10000000000 : ℝ)^4547 ≤ (6180005464251/20000000000000 : ℝ)^3523 := by
    have hnat : (4025518967 : ℕ)^4547*20000000000000^3523 ≤ 6180005464251^3523*10000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4025518967 10000000000 6180005464251 20000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (902745137/2000000000 : ℝ)^4547 ≤ (8954923665289/25000000000000 : ℝ)^3523 := by
    have hnat : (902745137 : ℕ)^4547*25000000000000^3523 ≤ 8954923665289^3523*2000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      902745137 2000000000 8954923665289 25000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4547/1024 : ℝ)) 4547 3523 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2131876729/5000000000 : ℝ), (4025518967/10000000000 : ℝ), (902745137/2000000000 : ℝ)] ![(33280278002633/100000000000000 : ℝ), (6180005464251/20000000000000 : ℝ), (8954923665289/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2131876729/5000000000 : ℝ)|^4547 ≤ (33280278002633/100000000000000 : ℝ)^3523
        have hw : |(2131876729/5000000000 : ℝ)|=(2131876729/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4025518967/10000000000 : ℝ)|^4547 ≤ (6180005464251/20000000000000 : ℝ)^3523
        have hw : |(4025518967/10000000000 : ℝ)|=(4025518967/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(902745137/2000000000 : ℝ)|^4547 ≤ (8954923665289/25000000000000 : ℝ)^3523
        have hw : |(902745137/2000000000 : ℝ)|=(902745137/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1525_s5_4 (p : ℝ) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-1849005861/10000000000 : ℝ)*x 0 + (1043867717/2000000000 : ℝ)*x 1 + (5430470133/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1849005861/10000000000 : ℝ)^4547 ≤ (11320498919179/100000000000000 : ℝ)^3523 := by
    have hnat : (1849005861 : ℕ)^4547*100000000000000^3523 ≤ 11320498919179^3523*10000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1849005861 10000000000 11320498919179 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1043867717/2000000000 : ℝ)^4547 ≤ (43205317151229/100000000000000 : ℝ)^3523 := by
    have hnat : (1043867717 : ℕ)^4547*100000000000000^3523 ≤ 43205317151229^3523*2000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1043867717 2000000000 43205317151229 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5430470133/10000000000 : ℝ)^4547 ≤ (9094836783521/20000000000000 : ℝ)^3523 := by
    have hnat : (5430470133 : ℕ)^4547*20000000000000^3523 ≤ 9094836783521^3523*10000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5430470133 10000000000 9094836783521 20000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4547/1024 : ℝ)) 4547 3523 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1849005861/10000000000 : ℝ), (1043867717/2000000000 : ℝ), (5430470133/10000000000 : ℝ)] ![(11320498919179/100000000000000 : ℝ), (43205317151229/100000000000000 : ℝ), (9094836783521/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1849005861/10000000000 : ℝ)|^4547 ≤ (11320498919179/100000000000000 : ℝ)^3523
        have hw : |(-1849005861/10000000000 : ℝ)|=(1849005861/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1043867717/2000000000 : ℝ)|^4547 ≤ (43205317151229/100000000000000 : ℝ)^3523
        have hw : |(1043867717/2000000000 : ℝ)|=(1043867717/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5430470133/10000000000 : ℝ)|^4547 ≤ (9094836783521/20000000000000 : ℝ)^3523
        have hw : |(5430470133/10000000000 : ℝ)|=(5430470133/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1525_s5_5 (p : ℝ) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5294754457/10000000000 : ℝ)*x 0 + (-872990253/5000000000 : ℝ)*x 1 + (5430470133/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5294754457/10000000000 : ℝ)^4547 ≤ (44012746879811/100000000000000 : ℝ)^3523 := by
    have hnat : (5294754457 : ℕ)^4547*100000000000000^3523 ≤ 44012746879811^3523*10000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5294754457 10000000000 44012746879811 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (872990253/5000000000 : ℝ)^4547 ≤ (5256534595427/50000000000000 : ℝ)^3523 := by
    have hnat : (872990253 : ℕ)^4547*50000000000000^3523 ≤ 5256534595427^3523*5000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      872990253 5000000000 5256534595427 50000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5430470133/10000000000 : ℝ)^4547 ≤ (9094836783521/20000000000000 : ℝ)^3523 := by
    have hnat : (5430470133 : ℕ)^4547*20000000000000^3523 ≤ 9094836783521^3523*10000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5430470133 10000000000 9094836783521 20000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4547/1024 : ℝ)) 4547 3523 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5294754457/10000000000 : ℝ), (-872990253/5000000000 : ℝ), (5430470133/10000000000 : ℝ)] ![(44012746879811/100000000000000 : ℝ), (5256534595427/50000000000000 : ℝ), (9094836783521/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5294754457/10000000000 : ℝ)|^4547 ≤ (44012746879811/100000000000000 : ℝ)^3523
        have hw : |(5294754457/10000000000 : ℝ)|=(5294754457/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-872990253/5000000000 : ℝ)|^4547 ≤ (5256534595427/50000000000000 : ℝ)^3523
        have hw : |(-872990253/5000000000 : ℝ)|=(872990253/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5430470133/10000000000 : ℝ)|^4547 ≤ (9094836783521/20000000000000 : ℝ)^3523
        have hw : |(5430470133/10000000000 : ℝ)|=(5430470133/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1525_s5_6 (p : ℝ) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5294754457/10000000000 : ℝ)*x 0 + (5430470133/10000000000 : ℝ)*x 1 + (-872990253/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5294754457/10000000000 : ℝ)^4547 ≤ (44012746879811/100000000000000 : ℝ)^3523 := by
    have hnat : (5294754457 : ℕ)^4547*100000000000000^3523 ≤ 44012746879811^3523*10000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5294754457 10000000000 44012746879811 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5430470133/10000000000 : ℝ)^4547 ≤ (9094836783521/20000000000000 : ℝ)^3523 := by
    have hnat : (5430470133 : ℕ)^4547*20000000000000^3523 ≤ 9094836783521^3523*10000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5430470133 10000000000 9094836783521 20000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (872990253/5000000000 : ℝ)^4547 ≤ (5256534595427/50000000000000 : ℝ)^3523 := by
    have hnat : (872990253 : ℕ)^4547*50000000000000^3523 ≤ 5256534595427^3523*5000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      872990253 5000000000 5256534595427 50000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4547/1024 : ℝ)) 4547 3523 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5294754457/10000000000 : ℝ), (5430470133/10000000000 : ℝ), (-872990253/5000000000 : ℝ)] ![(44012746879811/100000000000000 : ℝ), (9094836783521/20000000000000 : ℝ), (5256534595427/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5294754457/10000000000 : ℝ)|^4547 ≤ (44012746879811/100000000000000 : ℝ)^3523
        have hw : |(5294754457/10000000000 : ℝ)|=(5294754457/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5430470133/10000000000 : ℝ)|^4547 ≤ (9094836783521/20000000000000 : ℝ)^3523
        have hw : |(5430470133/10000000000 : ℝ)|=(5430470133/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-872990253/5000000000 : ℝ)|^4547 ≤ (5256534595427/50000000000000 : ℝ)^3523
        have hw : |(-872990253/5000000000 : ℝ)|=(872990253/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1525_s5_7 (p : ℝ) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2131909163/5000000000 : ℝ)*x 0 + (4511205599/10000000000 : ℝ)*x 1 + (805611581/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2131909163/5000000000 : ℝ)^4547 ≤ (8320232873043/25000000000000 : ℝ)^3523 := by
    have hnat : (2131909163 : ℕ)^4547*25000000000000^3523 ≤ 8320232873043^3523*5000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2131909163 5000000000 8320232873043 25000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4511205599/10000000000 : ℝ)^4547 ≤ (35793885187653/100000000000000 : ℝ)^3523 := by
    have hnat : (4511205599 : ℕ)^4547*100000000000000^3523 ≤ 35793885187653^3523*10000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4511205599 10000000000 35793885187653 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (805611581/2000000000 : ℝ)^4547 ≤ (30925183298503/100000000000000 : ℝ)^3523 := by
    have hnat : (805611581 : ℕ)^4547*100000000000000^3523 ≤ 30925183298503^3523*2000000000^4547 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      805611581 2000000000 30925183298503 100000000000000 4547 3523 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4547/1024 : ℝ)) 4547 3523 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2131909163/5000000000 : ℝ), (4511205599/10000000000 : ℝ), (805611581/2000000000 : ℝ)] ![(8320232873043/25000000000000 : ℝ), (35793885187653/100000000000000 : ℝ), (30925183298503/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2131909163/5000000000 : ℝ)|^4547 ≤ (8320232873043/25000000000000 : ℝ)^3523
        have hw : |(2131909163/5000000000 : ℝ)|=(2131909163/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4511205599/10000000000 : ℝ)|^4547 ≤ (35793885187653/100000000000000 : ℝ)^3523
        have hw : |(4511205599/10000000000 : ℝ)|=(4511205599/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(805611581/2000000000 : ℝ)|^4547 ≤ (30925183298503/100000000000000 : ℝ)^3523
        have hw : |(805611581/2000000000 : ℝ)|=(805611581/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1525_s5 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (164418641/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1549/10000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10959/100000 : ℝ)*pair X i i ≤ pair X i h) :
    (2193/20000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (3871/25000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (1549/10000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (10959/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (1549/10000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (10959/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (1549/10000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (10959/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (1549/10000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (10959/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (1549/10000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (10959/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (1549/10000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (10959/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (10959/100000 : ℝ) ^ (4545/1024 : ℝ) ≤ (5470736087127671/100000000000000000000 : ℝ) := by
    have hpowers : (10959/100000 : ℝ)^4545 ≤ (5470736087127671/100000000000000000000 : ℝ)^1024 := by
      have hnat : (10959 : ℕ)^4545*100000000000000000000^1024 ≤ 5470736087127671^1024*100000^4545 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10959 100000 5470736087127671 100000000000000000000 4545 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (10959/100000 : ℝ)) (X := (5470736087127671/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4545 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (1549/10000 : ℝ) ^ (4545/1024 : ℝ) ≤ (25413366569684883/100000000000000000000 : ℝ) := by
    have hpowers : (1549/10000 : ℝ)^4545 ≤ (25413366569684883/100000000000000000000 : ℝ)^1024 := by
      have hnat : (1549 : ℕ)^4545*100000000000000000000^1024 ≤ 25413366569684883^1024*10000^4545 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1549 10000 25413366569684883 100000000000000000000 4545 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1549/10000 : ℝ)) (X := (25413366569684883/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4545 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (50005470736087127671/50000000000000000000 : ℝ) ≤ (2000049300737911/2000000000000000 : ℝ) ^ (4545/1024 : ℝ) := by
    have hpowers : (50005470736087127671/50000000000000000000 : ℝ)^1024 ≤ (2000049300737911/2000000000000000 : ℝ)^4545 := by
      have hnat : (50005470736087127671 : ℕ)^1024*2000000000000000^4545 ≤ 2000049300737911^4545*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50005470736087127671 50000000000000000000 2000049300737911 2000000000000000 1024 4545 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2000049300737911/2000000000000000 : ℝ)) (X := (50005470736087127671/50000000000000000000 : ℝ)) (by norm_num) 4545 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (50015442051328406277/50000000000000000000 : ℝ) ≤ (10000695743421351/10000000000000000 : ℝ) ^ (4545/1024 : ℝ) := by
    have hpowers : (50015442051328406277/50000000000000000000 : ℝ)^1024 ≤ (10000695743421351/10000000000000000 : ℝ)^4545 := by
      have hnat : (50015442051328406277 : ℕ)^1024*10000000000000000^4545 ≤ 10000695743421351^4545*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50015442051328406277 50000000000000000000 10000695743421351 10000000000000000 1024 4545 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000695743421351/10000000000000000 : ℝ)) (X := (50015442051328406277/50000000000000000000 : ℝ)) (by norm_num) 4545 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (50025413366569684883/50000000000000000000 : ℝ) ≤ (10001144983153147/10000000000000000 : ℝ) ^ (4545/1024 : ℝ) := by
    have hpowers : (50025413366569684883/50000000000000000000 : ℝ)^1024 ≤ (10001144983153147/10000000000000000 : ℝ)^4545 := by
      have hnat : (50025413366569684883 : ℕ)^1024*10000000000000000^4545 ≤ 10001144983153147^4545*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50025413366569684883 50000000000000000000 10001144983153147 10000000000000000 1024 4545 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001144983153147/10000000000000000 : ℝ)) (X := (50025413366569684883/50000000000000000000 : ℝ)) (by norm_num) 4545 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(5470736087127671/100000000000000000000 : ℝ) ≤ ((1969620455294602999/1970000000000000000 : ℝ)+2*(4883040563/4925000000000 : ℝ)*(10959/100000 : ℝ))^(4545/1024 : ℝ) := by
    rw [show (1969620455294602999/1970000000000000000 : ℝ)+2*(4883040563/4925000000000 : ℝ)*(10959/100000 : ℝ)=(2000049300737911/2000000000000000 : ℝ) by norm_num, show 1+2*(5470736087127671/100000000000000000000 : ℝ)=(50005470736087127671/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(25413366569684883/100000000000000000000 : ℝ)+(5470736087127671/100000000000000000000 : ℝ) ≤ ((1969620455294602999/1970000000000000000 : ℝ)+(4883040563/4925000000000 : ℝ)*((1549/10000 : ℝ)+(10959/100000 : ℝ)))^(4545/1024 : ℝ) := by
    rw [show (1969620455294602999/1970000000000000000 : ℝ)+(4883040563/4925000000000 : ℝ)*((1549/10000 : ℝ)+(10959/100000 : ℝ))=(10000695743421351/10000000000000000 : ℝ) by norm_num, show 1+(25413366569684883/100000000000000000000 : ℝ)+(5470736087127671/100000000000000000000 : ℝ)=(50015442051328406277/50000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(25413366569684883/100000000000000000000 : ℝ) ≤ ((1969620455294602999/1970000000000000000 : ℝ)+2*(4883040563/4925000000000 : ℝ)*(1549/10000 : ℝ))^(4545/1024 : ℝ) := by
    rw [show (1969620455294602999/1970000000000000000 : ℝ)+2*(4883040563/4925000000000 : ℝ)*(1549/10000 : ℝ)=(10001144983153147/10000000000000000 : ℝ) by norm_num, show 1+2*(25413366569684883/100000000000000000000 : ℝ)=(50025413366569684883/50000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (1969620455294602999/1970000000000000000 : ℝ)*(X 1 0+X 2 0)+(4883040563/4925000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4545/1024 : ℝ)) (lo := (10959/100000 : ℝ)) (hi := (1549/10000 : ℝ)) (c := (1969620455294602999/1970000000000000000 : ℝ)) (alpha := (4883040563/4925000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (1969620455294602999/1970000000000000000 : ℝ)*(X 0 1+X 2 1)+(4883040563/4925000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4545/1024 : ℝ)) (lo := (10959/100000 : ℝ)) (hi := (1549/10000 : ℝ)) (c := (1969620455294602999/1970000000000000000 : ℝ)) (alpha := (4883040563/4925000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (1969620455294602999/1970000000000000000 : ℝ)*(X 0 2+X 1 2)+(4883040563/4925000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4545/1024 : ℝ)) (lo := (10959/100000 : ℝ)) (hi := (1549/10000 : ℝ)) (c := (1969620455294602999/1970000000000000000 : ℝ)) (alpha := (4883040563/4925000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-924488761/5000000000 : ℝ)*X 0 0+(543157957/1000000000 : ℝ)*X 0 1+(5218237179/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1525_s5_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5350866909/10000000000 : ℝ)*X 1 0+(-979106699/5000000000 : ℝ)*X 1 1+(2609118543/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1525_s5_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5350866839/10000000000 : ℝ)*X 2 0+(1304559317/2500000000 : ℝ)*X 2 1+(-1958213251/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1525_s5_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((2131876729/5000000000 : ℝ)*X 0 0+(4025518967/10000000000 : ℝ)*X 0 1+(902745137/2000000000 : ℝ)*X 0 2+(2131876729/5000000000 : ℝ)*X 1 0+(4025518967/10000000000 : ℝ)*X 1 1+(902745137/2000000000 : ℝ)*X 1 2+(2131876729/5000000000 : ℝ)*X 2 0+(4025518967/10000000000 : ℝ)*X 2 1+(902745137/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1525_s5_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-1849005861/10000000000 : ℝ)*X 0 0+(1043867717/2000000000 : ℝ)*X 0 1+(5430470133/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1525_s5_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((5294754457/10000000000 : ℝ)*X 1 0+(-872990253/5000000000 : ℝ)*X 1 1+(5430470133/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1525_s5_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5294754457/10000000000 : ℝ)*X 2 0+(5430470133/10000000000 : ℝ)*X 2 1+(-872990253/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1525_s5_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((2131909163/5000000000 : ℝ)*X 0 0+(4511205599/10000000000 : ℝ)*X 0 1+(805611581/2000000000 : ℝ)*X 0 2+(2131909163/5000000000 : ℝ)*X 1 0+(4511205599/10000000000 : ℝ)*X 1 1+(805611581/2000000000 : ℝ)*X 1 2+(2131909163/5000000000 : ℝ)*X 2 0+(4511205599/10000000000 : ℝ)*X 2 1+(805611581/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1525_s5_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (35806305499455215564632401/24625000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (46699399/6250000000000 : ℝ)*(base19) + (168952431/25000000000000 : ℝ)*(base23) + (2691787/50000000000000 : ℝ)*(lower2) + (4965337/20000000000000 : ℝ)*(upper3) + (18884389/12500000000000 : ℝ)*(upper5) + (1683911672071533/50000000000000 : ℝ)*(major0) + (1683911672071533/50000000000000 : ℝ)*(major1) + (1683911672071533/50000000000000 : ℝ)*(major2) + (4687310938552733/100000000000000 : ℝ)*(sp0) + (4687323802345817/100000000000000 : ℝ)*(sp1) + (1171830968431619/25000000000000 : ℝ)*(sp2) + (2048318083631479/100000000000000 : ℝ)*(sp3) + (3402745867/25000000000000 : ℝ)*(sp4) + (160265987/4000000000000 : ℝ)*(sp7) + (1024161045140577/50000000000000 : ℝ)*(f.failure) + (4687324549536201/100000000000000 : ℝ)*(f.sum) + (2929539504751/492500000000000000000000000 : ℝ)*base65 + (401006675242072533/98500000000000000000000000000000 : ℝ)*base68 + (9165021957427467/98500000000000000000000000000000 : ℝ)*base69 + (862464200976572533/98500000000000000000000000000000 : ℝ)*base72 + (42017382761/123125000000000000000000000 : ℝ)*base74 + (635315337426072533/98500000000000000000000000000000 : ℝ)*base76 + (372412882510072533/98500000000000000000000000000000 : ℝ)*base78 + (286897378075072533/98500000000000000000000000000000 : ℝ)*base80 + (143240131671/492500000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base88 + (24295857/5000000000000000000000 : ℝ)*base89 + (24295857/5000000000000000000000 : ℝ)*base91 + (24295857/5000000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (632212163087511161628628701/98500000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (129476837/12500000000000 : ℝ)*(base19) + (70210167/6250000000000 : ℝ)*(base23) + (85217117/25000000000000 : ℝ)*(lower1) + (132450157/100000000000000 : ℝ)*(upper3) + (39640643/100000000000000 : ℝ)*(lower4) + (2072481/1562500000000 : ℝ)*(upper5) + (3403060092410567/100000000000000 : ℝ)*(major0) + (3403060092410567/100000000000000 : ℝ)*(major1) + (3403060092410567/100000000000000 : ℝ)*(major2) + (1196501699/100000000000000 : ℝ)*(sp2) + (4736366765451451/100000000000000 : ℝ)*(sp4) + (947273145927351/20000000000000 : ℝ)*(sp5) + (118409111139677/2500000000000 : ℝ)*(sp6) + (51743830135577/2500000000000 : ℝ)*(sp7) + (51743830135577/2500000000000 : ℝ)*(f.failure) + (4736366765451451/100000000000000 : ℝ)*(f.sum) + (630805305581/985000000000000000000000000 : ℝ)*base66 + (4225032578869109567/197000000000000000000000000000000 : ℝ)*base68 + (539846091414890433/197000000000000000000000000000000 : ℝ)*base69 + (7195885042789109567/197000000000000000000000000000000 : ℝ)*base72 + (132123665117/492500000000000000000000000 : ℝ)*base73 + (12350089581310890433/197000000000000000000000000000000 : ℝ)*base75 + (1812805183968890433/197000000000000000000000000000000 : ℝ)*base77 + (623282583141890433/197000000000000000000000000000000 : ℝ)*base79 + (201754417949/985000000000000000000000000 : ℝ)*base81 + (1409143/250000000000000000000 : ℝ)*base90 + (1409143/250000000000000000000 : ℝ)*base92 + (1409143/250000000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1525_s5 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (164418641/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1549/10000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10959/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2193/20000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (3871/25000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1525_s5 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1525_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (164418641/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (15949/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10537/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2193/20000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (3871/25000 : ℝ)*pair X i i := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1525_s3 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_w1525_s4 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_w1525_s5 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  exact h2
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (4545/1024 : ℝ) ≤ p) (hpb : p ≤ (4547/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (164418641/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (15949/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10537/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2193/20000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (3871/25000 : ℝ)*pair X i i := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1525_b1 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution

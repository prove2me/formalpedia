-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1721_b1
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T02:00:12.32073+00:00
-- url     : https://prove2.me/submissions/074709f0-b30c-4926-902b-a24ea8c55823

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
theorem support_rectangle_w1721_s3_0 (p : ℝ) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-21457893/156250000 : ℝ)*x 0 + (5463091791/10000000000 : ℝ)*x 1 + (1027906783/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (21457893/156250000 : ℝ)^5391 ≤ (4310777123499/50000000000000 : ℝ)^4367 := by
    have hnat : (21457893 : ℕ)^5391*50000000000000^4367 ≤ 4310777123499^4367*156250000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      21457893 156250000 4310777123499 50000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5463091791/10000000000 : ℝ)^5391 ≤ (9482034225581/20000000000000 : ℝ)^4367 := by
    have hnat : (5463091791 : ℕ)^5391*20000000000000^4367 ≤ 9482034225581^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5463091791 10000000000 9482034225581 20000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1027906783/2000000000 : ℝ)^5391 ≤ (4396827460289/10000000000000 : ℝ)^4367 := by
    have hnat : (1027906783 : ℕ)^5391*10000000000000^4367 ≤ 4396827460289^4367*2000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1027906783 2000000000 4396827460289 10000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5391/1024 : ℝ)) 5391 4367 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-21457893/156250000 : ℝ), (5463091791/10000000000 : ℝ), (1027906783/2000000000 : ℝ)] ![(4310777123499/50000000000000 : ℝ), (9482034225581/20000000000000 : ℝ), (4396827460289/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-21457893/156250000 : ℝ)|^5391 ≤ (4310777123499/50000000000000 : ℝ)^4367
        have hw : |(-21457893/156250000 : ℝ)|=(21457893/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5463091791/10000000000 : ℝ)|^5391 ≤ (9482034225581/20000000000000 : ℝ)^4367
        have hw : |(5463091791/10000000000 : ℝ)|=(5463091791/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1027906783/2000000000 : ℝ)|^5391 ≤ (4396827460289/10000000000000 : ℝ)^4367
        have hw : |(1027906783/2000000000 : ℝ)|=(1027906783/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1721_s3_1 (p : ℝ) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2669909291/5000000000 : ℝ)*x 0 + (-1540929207/10000000000 : ℝ)*x 1 + (1284883479/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2669909291/5000000000 : ℝ)^5391 ≤ (46093034904211/100000000000000 : ℝ)^4367 := by
    have hnat : (2669909291 : ℕ)^5391*100000000000000^4367 ≤ 46093034904211^4367*5000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2669909291 5000000000 46093034904211 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1540929207/10000000000 : ℝ)^5391 ≤ (4969345237381/50000000000000 : ℝ)^4367 := by
    have hnat : (1540929207 : ℕ)^5391*50000000000000^4367 ≤ 4969345237381^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1540929207 10000000000 4969345237381 50000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1284883479/2500000000 : ℝ)^5391 ≤ (43968274613451/100000000000000 : ℝ)^4367 := by
    have hnat : (1284883479 : ℕ)^5391*100000000000000^4367 ≤ 43968274613451^4367*2500000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1284883479 2500000000 43968274613451 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5391/1024 : ℝ)) 5391 4367 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2669909291/5000000000 : ℝ), (-1540929207/10000000000 : ℝ), (1284883479/2500000000 : ℝ)] ![(46093034904211/100000000000000 : ℝ), (4969345237381/50000000000000 : ℝ), (43968274613451/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2669909291/5000000000 : ℝ)|^5391 ≤ (46093034904211/100000000000000 : ℝ)^4367
        have hw : |(2669909291/5000000000 : ℝ)|=(2669909291/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1540929207/10000000000 : ℝ)|^5391 ≤ (4969345237381/50000000000000 : ℝ)^4367
        have hw : |(-1540929207/10000000000 : ℝ)|=(1540929207/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1284883479/2500000000 : ℝ)|^5391 ≤ (43968274613451/100000000000000 : ℝ)^4367
        have hw : |(1284883479/2500000000 : ℝ)|=(1284883479/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1721_s3_2 (p : ℝ) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2669909291/5000000000 : ℝ)*x 0 + (1284883479/2500000000 : ℝ)*x 1 + (-770464603/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2669909291/5000000000 : ℝ)^5391 ≤ (46093034904211/100000000000000 : ℝ)^4367 := by
    have hnat : (2669909291 : ℕ)^5391*100000000000000^4367 ≤ 46093034904211^4367*5000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2669909291 5000000000 46093034904211 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1284883479/2500000000 : ℝ)^5391 ≤ (43968274613451/100000000000000 : ℝ)^4367 := by
    have hnat : (1284883479 : ℕ)^5391*100000000000000^4367 ≤ 43968274613451^4367*2500000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1284883479 2500000000 43968274613451 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (770464603/5000000000 : ℝ)^5391 ≤ (24846726167/250000000000 : ℝ)^4367 := by
    have hnat : (770464603 : ℕ)^5391*250000000000^4367 ≤ 24846726167^4367*5000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      770464603 5000000000 24846726167 250000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5391/1024 : ℝ)) 5391 4367 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2669909291/5000000000 : ℝ), (1284883479/2500000000 : ℝ), (-770464603/5000000000 : ℝ)] ![(46093034904211/100000000000000 : ℝ), (43968274613451/100000000000000 : ℝ), (24846726167/250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2669909291/5000000000 : ℝ)|^5391 ≤ (46093034904211/100000000000000 : ℝ)^4367
        have hw : |(2669909291/5000000000 : ℝ)|=(2669909291/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1284883479/2500000000 : ℝ)|^5391 ≤ (43968274613451/100000000000000 : ℝ)^4367
        have hw : |(1284883479/2500000000 : ℝ)|=(1284883479/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-770464603/5000000000 : ℝ)|^5391 ≤ (24846726167/250000000000 : ℝ)^4367
        have hw : |(-770464603/5000000000 : ℝ)|=(770464603/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1721_s3_3 (p : ℝ) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (255677161/625000000 : ℝ)*x 0 + (3627385363/10000000000 : ℝ)*x 1 + (917805641/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (255677161/625000000 : ℝ)^5391 ≤ (33173193315453/100000000000000 : ℝ)^4367 := by
    have hnat : (255677161 : ℕ)^5391*100000000000000^4367 ≤ 33173193315453^4367*625000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      255677161 625000000 33173193315453 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3627385363/10000000000 : ℝ)^5391 ≤ (28597272925137/100000000000000 : ℝ)^4367 := by
    have hnat : (3627385363 : ℕ)^5391*100000000000000^4367 ≤ 28597272925137^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3627385363 10000000000 28597272925137 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (917805641/2000000000 : ℝ)^5391 ≤ (3822953375103/10000000000000 : ℝ)^4367 := by
    have hnat : (917805641 : ℕ)^5391*10000000000000^4367 ≤ 3822953375103^4367*2000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      917805641 2000000000 3822953375103 10000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5391/1024 : ℝ)) 5391 4367 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(255677161/625000000 : ℝ), (3627385363/10000000000 : ℝ), (917805641/2000000000 : ℝ)] ![(33173193315453/100000000000000 : ℝ), (28597272925137/100000000000000 : ℝ), (3822953375103/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(255677161/625000000 : ℝ)|^5391 ≤ (33173193315453/100000000000000 : ℝ)^4367
        have hw : |(255677161/625000000 : ℝ)|=(255677161/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3627385363/10000000000 : ℝ)|^5391 ≤ (28597272925137/100000000000000 : ℝ)^4367
        have hw : |(3627385363/10000000000 : ℝ)|=(3627385363/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(917805641/2000000000 : ℝ)|^5391 ≤ (3822953375103/10000000000000 : ℝ)^4367
        have hw : |(917805641/2000000000 : ℝ)|=(917805641/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1721_s3_4 (p : ℝ) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-274689973/2000000000 : ℝ)*x 0 + (514315157/1000000000 : ℝ)*x 1 + (2729710143/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (274689973/2000000000 : ℝ)^5391 ≤ (862267579423/10000000000000 : ℝ)^4367 := by
    have hnat : (274689973 : ℕ)^5391*10000000000000^4367 ≤ 862267579423^4367*2000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      274689973 2000000000 862267579423 10000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (514315157/1000000000 : ℝ)^5391 ≤ (22003241763433/50000000000000 : ℝ)^4367 := by
    have hnat : (514315157 : ℕ)^5391*50000000000000^4367 ≤ 22003241763433^4367*1000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      514315157 1000000000 22003241763433 50000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2729710143/5000000000 : ℝ)^5391 ≤ (47370840664609/100000000000000 : ℝ)^4367 := by
    have hnat : (2729710143 : ℕ)^5391*100000000000000^4367 ≤ 47370840664609^4367*5000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2729710143 5000000000 47370840664609 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5391/1024 : ℝ)) 5391 4367 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-274689973/2000000000 : ℝ), (514315157/1000000000 : ℝ), (2729710143/5000000000 : ℝ)] ![(862267579423/10000000000000 : ℝ), (22003241763433/50000000000000 : ℝ), (47370840664609/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-274689973/2000000000 : ℝ)|^5391 ≤ (862267579423/10000000000000 : ℝ)^4367
        have hw : |(-274689973/2000000000 : ℝ)|=(274689973/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(514315157/1000000000 : ℝ)|^5391 ≤ (22003241763433/50000000000000 : ℝ)^4367
        have hw : |(514315157/1000000000 : ℝ)|=(514315157/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2729710143/5000000000 : ℝ)|^5391 ≤ (47370840664609/100000000000000 : ℝ)^4367
        have hw : |(2729710143/5000000000 : ℝ)|=(2729710143/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1721_s3_5 (p : ℝ) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (656650727/1250000000 : ℝ)*x 0 + (-1221042861/10000000000 : ℝ)*x 1 + (5459420249/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (656650727/1250000000 : ℝ)^5391 ≤ (11292962551123/25000000000000 : ℝ)^4367 := by
    have hnat : (656650727 : ℕ)^5391*25000000000000^4367 ≤ 11292962551123^4367*1250000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      656650727 1250000000 11292962551123 25000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1221042861/10000000000 : ℝ)^5391 ≤ (1491461901511/20000000000000 : ℝ)^4367 := by
    have hnat : (1221042861 : ℕ)^5391*20000000000000^4367 ≤ 1491461901511^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1221042861 10000000000 1491461901511 20000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5459420249/10000000000 : ℝ)^5391 ≤ (47370840268283/100000000000000 : ℝ)^4367 := by
    have hnat : (5459420249 : ℕ)^5391*100000000000000^4367 ≤ 47370840268283^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5459420249 10000000000 47370840268283 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5391/1024 : ℝ)) 5391 4367 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(656650727/1250000000 : ℝ), (-1221042861/10000000000 : ℝ), (5459420249/10000000000 : ℝ)] ![(11292962551123/25000000000000 : ℝ), (1491461901511/20000000000000 : ℝ), (47370840268283/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(656650727/1250000000 : ℝ)|^5391 ≤ (11292962551123/25000000000000 : ℝ)^4367
        have hw : |(656650727/1250000000 : ℝ)|=(656650727/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1221042861/10000000000 : ℝ)|^5391 ≤ (1491461901511/20000000000000 : ℝ)^4367
        have hw : |(-1221042861/10000000000 : ℝ)|=(1221042861/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5459420249/10000000000 : ℝ)|^5391 ≤ (47370840268283/100000000000000 : ℝ)^4367
        have hw : |(5459420249/10000000000 : ℝ)|=(5459420249/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1721_s3_6 (p : ℝ) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5253205809/10000000000 : ℝ)*x 0 + (272971013/500000000 : ℝ)*x 1 + (-1221042857/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5253205809/10000000000 : ℝ)^5391 ≤ (9034370026037/20000000000000 : ℝ)^4367 := by
    have hnat : (5253205809 : ℕ)^5391*20000000000000^4367 ≤ 9034370026037^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5253205809 10000000000 9034370026037 20000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (272971013/500000000 : ℝ)^5391 ≤ (4737084038611/10000000000000 : ℝ)^4367 := by
    have hnat : (272971013 : ℕ)^5391*10000000000000^4367 ≤ 4737084038611^4367*500000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      272971013 500000000 4737084038611 10000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1221042857/10000000000 : ℝ)^5391 ≤ (7457309477397/100000000000000 : ℝ)^4367 := by
    have hnat : (1221042857 : ℕ)^5391*100000000000000^4367 ≤ 7457309477397^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1221042857 10000000000 7457309477397 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5391/1024 : ℝ)) 5391 4367 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5253205809/10000000000 : ℝ), (272971013/500000000 : ℝ), (-1221042857/10000000000 : ℝ)] ![(9034370026037/20000000000000 : ℝ), (4737084038611/10000000000000 : ℝ), (7457309477397/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5253205809/10000000000 : ℝ)|^5391 ≤ (9034370026037/20000000000000 : ℝ)^4367
        have hw : |(5253205809/10000000000 : ℝ)|=(5253205809/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(272971013/500000000 : ℝ)|^5391 ≤ (4737084038611/10000000000000 : ℝ)^4367
        have hw : |(272971013/500000000 : ℝ)|=(272971013/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1221042857/10000000000 : ℝ)|^5391 ≤ (7457309477397/100000000000000 : ℝ)^4367
        have hw : |(-1221042857/10000000000 : ℝ)|=(1221042857/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1721_s3_7 (p : ℝ) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (818252949/2000000000 : ℝ)*x 0 + (915655239/2000000000 : ℝ)*x 1 + (3638297453/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (818252949/2000000000 : ℝ)^5391 ≤ (33177499632147/100000000000000 : ℝ)^4367 := by
    have hnat : (818252949 : ℕ)^5391*100000000000000^4367 ≤ 33177499632147^4367*2000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      818252949 2000000000 33177499632147 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (915655239/2000000000 : ℝ)^5391 ≤ (38118989875517/100000000000000 : ℝ)^4367 := by
    have hnat : (915655239 : ℕ)^5391*100000000000000^4367 ≤ 38118989875517^4367*2000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      915655239 2000000000 38118989875517 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3638297453/10000000000 : ℝ)^5391 ≤ (14351755235881/50000000000000 : ℝ)^4367 := by
    have hnat : (3638297453 : ℕ)^5391*50000000000000^4367 ≤ 14351755235881^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3638297453 10000000000 14351755235881 50000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5391/1024 : ℝ)) 5391 4367 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(818252949/2000000000 : ℝ), (915655239/2000000000 : ℝ), (3638297453/10000000000 : ℝ)] ![(33177499632147/100000000000000 : ℝ), (38118989875517/100000000000000 : ℝ), (14351755235881/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(818252949/2000000000 : ℝ)|^5391 ≤ (33177499632147/100000000000000 : ℝ)^4367
        have hw : |(818252949/2000000000 : ℝ)|=(818252949/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(915655239/2000000000 : ℝ)|^5391 ≤ (38118989875517/100000000000000 : ℝ)^4367
        have hw : |(915655239/2000000000 : ℝ)|=(915655239/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3638297453/10000000000 : ℝ)|^5391 ≤ (14351755235881/50000000000000 : ℝ)^4367
        have hw : |(3638297453/10000000000 : ℝ)|=(3638297453/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1721_s3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (24825557/12500000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (8511/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10087/100000 : ℝ)*pair X i i ≤ pair X i h) :
    (5047/50000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (8507/50000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (8511/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (10087/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (8511/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (10087/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (8511/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (10087/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (8511/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (10087/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (8511/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (10087/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (8511/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (10087/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (10087/100000 : ℝ) ^ (5383/1024 : ℝ) ≤ (289674584783139/50000000000000000000 : ℝ) := by
    have hpowers : (10087/100000 : ℝ)^5383 ≤ (289674584783139/50000000000000000000 : ℝ)^1024 := by
      have hnat : (10087 : ℕ)^5383*50000000000000000000^1024 ≤ 289674584783139^1024*100000^5383 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10087 100000 289674584783139 50000000000000000000 5383 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (10087/100000 : ℝ)) (X := (289674584783139/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 5383 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (8511/50000 : ℝ) ^ (5383/1024 : ℝ) ≤ (9068778902005927/100000000000000000000 : ℝ) := by
    have hpowers : (8511/50000 : ℝ)^5383 ≤ (9068778902005927/100000000000000000000 : ℝ)^1024 := by
      have hnat : (8511 : ℕ)^5383*100000000000000000000^1024 ≤ 9068778902005927^1024*50000^5383 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        8511 50000 9068778902005927 100000000000000000000 5383 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (8511/50000 : ℝ)) (X := (9068778902005927/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 5383 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (25000289674584783139/25000000000000000000 : ℝ) ≤ (10000022041640961/10000000000000000 : ℝ) ^ (5383/1024 : ℝ) := by
    have hpowers : (25000289674584783139/25000000000000000000 : ℝ)^1024 ≤ (10000022041640961/10000000000000000 : ℝ)^5383 := by
      have hnat : (25000289674584783139 : ℕ)^1024*10000000000000000^5383 ≤ 10000022041640961^5383*25000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25000289674584783139 25000000000000000000 10000022041640961 10000000000000000 1024 5383 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000022041640961/10000000000000000 : ℝ)) (X := (25000289674584783139/25000000000000000000 : ℝ)) (by norm_num) 5383 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (20001929625614314441/20000000000000000000 : ℝ) ≤ (5000091763860569/5000000000000000 : ℝ) ^ (5383/1024 : ℝ) := by
    have hpowers : (20001929625614314441/20000000000000000000 : ℝ)^1024 ≤ (5000091763860569/5000000000000000 : ℝ)^5383 := by
      have hnat : (20001929625614314441 : ℕ)^1024*5000000000000000^5383 ≤ 5000091763860569^5383*20000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        20001929625614314441 20000000000000000000 5000091763860569 5000000000000000 1024 5383 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000091763860569/5000000000000000 : ℝ)) (X := (20001929625614314441/20000000000000000000 : ℝ)) (by norm_num) 5383 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (50009068778902005927/50000000000000000000 : ℝ) ≤ (2000069002760263/2000000000000000 : ℝ) ^ (5383/1024 : ℝ) := by
    have hpowers : (50009068778902005927/50000000000000000000 : ℝ)^1024 ≤ (2000069002760263/2000000000000000 : ℝ)^5383 := by
      have hnat : (50009068778902005927 : ℕ)^1024*2000000000000000^5383 ≤ 2000069002760263^5383*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50009068778902005927 50000000000000000000 2000069002760263 2000000000000000 1024 5383 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2000069002760263/2000000000000000 : ℝ)) (X := (50009068778902005927/50000000000000000000 : ℝ)) (by norm_num) 5383 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(289674584783139/50000000000000000000 : ℝ) ≤ ((69346895038598573737/69350000000000000000 : ℝ)+2*(161486080177/693500000000000 : ℝ)*(10087/100000 : ℝ))^(5383/1024 : ℝ) := by
    rw [show (69346895038598573737/69350000000000000000 : ℝ)+2*(161486080177/693500000000000 : ℝ)*(10087/100000 : ℝ)=(10000022041640961/10000000000000000 : ℝ) by norm_num, show 1+2*(289674584783139/50000000000000000000 : ℝ)=(25000289674584783139/25000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(9068778902005927/100000000000000000000 : ℝ)+(289674584783139/50000000000000000000 : ℝ) ≤ ((69346895038598573737/69350000000000000000 : ℝ)+(161486080177/693500000000000 : ℝ)*((8511/50000 : ℝ)+(10087/100000 : ℝ)))^(5383/1024 : ℝ) := by
    rw [show (69346895038598573737/69350000000000000000 : ℝ)+(161486080177/693500000000000 : ℝ)*((8511/50000 : ℝ)+(10087/100000 : ℝ))=(5000091763860569/5000000000000000 : ℝ) by norm_num, show 1+(9068778902005927/100000000000000000000 : ℝ)+(289674584783139/50000000000000000000 : ℝ)=(20001929625614314441/20000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(9068778902005927/100000000000000000000 : ℝ) ≤ ((69346895038598573737/69350000000000000000 : ℝ)+2*(161486080177/693500000000000 : ℝ)*(8511/50000 : ℝ))^(5383/1024 : ℝ) := by
    rw [show (69346895038598573737/69350000000000000000 : ℝ)+2*(161486080177/693500000000000 : ℝ)*(8511/50000 : ℝ)=(2000069002760263/2000000000000000 : ℝ) by norm_num, show 1+2*(9068778902005927/100000000000000000000 : ℝ)=(50009068778902005927/50000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (69346895038598573737/69350000000000000000 : ℝ)*(X 1 0+X 2 0)+(161486080177/693500000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (5383/1024 : ℝ)) (lo := (10087/100000 : ℝ)) (hi := (8511/50000 : ℝ)) (c := (69346895038598573737/69350000000000000000 : ℝ)) (alpha := (161486080177/693500000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (69346895038598573737/69350000000000000000 : ℝ)*(X 0 1+X 2 1)+(161486080177/693500000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (5383/1024 : ℝ)) (lo := (10087/100000 : ℝ)) (hi := (8511/50000 : ℝ)) (c := (69346895038598573737/69350000000000000000 : ℝ)) (alpha := (161486080177/693500000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (69346895038598573737/69350000000000000000 : ℝ)*(X 0 2+X 1 2)+(161486080177/693500000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (5383/1024 : ℝ)) (lo := (10087/100000 : ℝ)) (hi := (8511/50000 : ℝ)) (c := (69346895038598573737/69350000000000000000 : ℝ)) (alpha := (161486080177/693500000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-21457893/156250000 : ℝ)*X 0 0+(5463091791/10000000000 : ℝ)*X 0 1+(1027906783/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1721_s3_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((2669909291/5000000000 : ℝ)*X 1 0+(-1540929207/10000000000 : ℝ)*X 1 1+(1284883479/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1721_s3_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((2669909291/5000000000 : ℝ)*X 2 0+(1284883479/2500000000 : ℝ)*X 2 1+(-770464603/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1721_s3_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((255677161/625000000 : ℝ)*X 0 0+(3627385363/10000000000 : ℝ)*X 0 1+(917805641/2000000000 : ℝ)*X 0 2+(255677161/625000000 : ℝ)*X 1 0+(3627385363/10000000000 : ℝ)*X 1 1+(917805641/2000000000 : ℝ)*X 1 2+(255677161/625000000 : ℝ)*X 2 0+(3627385363/10000000000 : ℝ)*X 2 1+(917805641/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1721_s3_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-274689973/2000000000 : ℝ)*X 0 0+(514315157/1000000000 : ℝ)*X 0 1+(2729710143/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1721_s3_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((656650727/1250000000 : ℝ)*X 1 0+(-1221042861/10000000000 : ℝ)*X 1 1+(5459420249/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1721_s3_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5253205809/10000000000 : ℝ)*X 2 0+(272971013/500000000 : ℝ)*X 2 1+(-1221042857/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1721_s3_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((818252949/2000000000 : ℝ)*X 0 0+(915655239/2000000000 : ℝ)*X 0 1+(3638297453/10000000000 : ℝ)*X 0 2+(818252949/2000000000 : ℝ)*X 1 0+(915655239/2000000000 : ℝ)*X 1 1+(3638297453/10000000000 : ℝ)*X 1 2+(818252949/2000000000 : ℝ)*X 2 0+(915655239/2000000000 : ℝ)*X 2 1+(3638297453/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1721_s3_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (4248054333626929309885561221/1733750000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (44538691/12500000000000 : ℝ)*(base19) + (334903431/100000000000000 : ℝ)*(base23) + (11430467/100000000000000 : ℝ)*(lower2) + (29555913/50000000000000 : ℝ)*(upper3) + (1774397/4000000000000 : ℝ)*(upper5) + (2065267013691089/100000000000000 : ℝ)*(major0) + (2065267013691089/100000000000000 : ℝ)*(major1) + (2065267013691089/100000000000000 : ℝ)*(major2) + (386330100624211/12500000000000 : ℝ)*(sp0) + (154532201216873/5000000000000 : ℝ)*(sp1) + (3090644045743557/100000000000000 : ℝ)*(sp2) + (64993016493109/6250000000000 : ℝ)*(sp3) + (3575653301/100000000000000 : ℝ)*(sp4) + (1301171721/100000000000000 : ℝ)*(sp7) + (207977913012293/20000000000000 : ℝ)*(f.failure) + (772661095161747/25000000000000 : ℝ)*(f.sum) + (102259884569147/34675000000000000000000000000 : ℝ)*base66 + (24550941364493370407/6935000000000000000000000000000000 : ℝ)*base68 + (1328382226616629593/6935000000000000000000000000000000 : ℝ)*base69 + (35090752385166629593/6935000000000000000000000000000000 : ℝ)*base71 + (25847353064243/8668750000000000000000000000 : ℝ)*base74 + (21577883497626629593/6935000000000000000000000000000000 : ℝ)*base75 + (3684256346676629593/6935000000000000000000000000000000 : ℝ)*base77 + (50995263140716629593/6935000000000000000000000000000000 : ℝ)*base79 + (9401293283707/8668750000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base83 + (927799/250000000000000000000 : ℝ)*base90 + (927799/250000000000000000000 : ℝ)*base92 + (927799/250000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (336384264676687340333271/34675000000000000000000000000 : ℝ) := by norm_num
    linear_combination (163419123/12500000000000 : ℝ)*(base19) + (1417968421/100000000000000 : ℝ)*(base23) + (381292089/100000000000000 : ℝ)*(lower1) + (200623103/100000000000000 : ℝ)*(upper3) + (1299389/2500000000000 : ℝ)*(lower4) + (50632323/25000000000000 : ℝ)*(upper5) + (528213177046471/25000000000000 : ℝ)*(major0) + (528213177046471/25000000000000 : ℝ)*(major1) + (528213177046471/25000000000000 : ℝ)*(major2) + (963634759/100000000000000 : ℝ)*(sp2) + (316185549428819/10000000000000 : ℝ)*(sp4) + (1580927093467603/50000000000000 : ℝ)*(sp5) + (316185311268501/10000000000000 : ℝ)*(sp6) + (1063849598714887/100000000000000 : ℝ)*(sp7) + (1063849598714887/100000000000000 : ℝ)*(f.failure) + (316185549428819/10000000000000 : ℝ)*(f.sum) + (141327615797593/34675000000000000000000000000 : ℝ)*base65 + (19101639560887917873/1733750000000000000000000000000000 : ℝ)*base68 + (624254218240417873/1733750000000000000000000000000000 : ℝ)*base70 + (74885219017859582127/1733750000000000000000000000000000 : ℝ)*base71 + (43323213398857/34675000000000000000000000000 : ℝ)*base74 + (149741865276512082127/1733750000000000000000000000000000 : ℝ)*base75 + (136049783754582127/1733750000000000000000000000000000 : ℝ)*base77 + (6407695141547917873/1733750000000000000000000000000000 : ℝ)*base80 + (66056047389743/34675000000000000000000000000 : ℝ)*base81 + (3967059/1250000000000000000000 : ℝ)*base89 + (3967059/1250000000000000000000 : ℝ)*base91 + (3967059/1250000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1721_s3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (24825557/12500000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (8511/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10087/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (5047/50000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (8507/50000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1721_s3 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1721_box_0 (p : ℝ) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-212594343/2000000000 : ℝ)*x 0 + (1082296143/2000000000 : ℝ)*x 1 + (135287019/250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (212594343/2000000000 : ℝ)^5391 ≤ (628426887721/10000000000000 : ℝ)^4367 := by
    have hnat : (212594343 : ℕ)^5391*10000000000000^4367 ≤ 628426887721^4367*2000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      212594343 2000000000 628426887721 10000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1082296143/2000000000 : ℝ)^5391 ≤ (4685786531691/10000000000000 : ℝ)^4367 := by
    have hnat : (1082296143 : ℕ)^5391*10000000000000^4367 ≤ 4685786531691^4367*2000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1082296143 2000000000 4685786531691 10000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (135287019/250000000 : ℝ)^5391 ≤ (11714466449483/25000000000000 : ℝ)^4367 := by
    have hnat : (135287019 : ℕ)^5391*25000000000000^4367 ≤ 11714466449483^4367*250000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      135287019 250000000 11714466449483 25000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5391/1024 : ℝ)) 5391 4367 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-212594343/2000000000 : ℝ), (1082296143/2000000000 : ℝ), (135287019/250000000 : ℝ)] ![(628426887721/10000000000000 : ℝ), (4685786531691/10000000000000 : ℝ), (11714466449483/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-212594343/2000000000 : ℝ)|^5391 ≤ (628426887721/10000000000000 : ℝ)^4367
        have hw : |(-212594343/2000000000 : ℝ)|=(212594343/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1082296143/2000000000 : ℝ)|^5391 ≤ (4685786531691/10000000000000 : ℝ)^4367
        have hw : |(1082296143/2000000000 : ℝ)|=(1082296143/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(135287019/250000000 : ℝ)|^5391 ≤ (11714466449483/25000000000000 : ℝ)^4367
        have hw : |(135287019/250000000 : ℝ)|=(135287019/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1721_box_1 (p : ℝ) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5224790229/10000000000 : ℝ)*x 0 + (-1327990189/10000000000 : ℝ)*x 1 + (5411480703/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5224790229/10000000000 : ℝ)^5391 ≤ (1402200113697/3125000000000 : ℝ)^4367 := by
    have hnat : (5224790229 : ℕ)^5391*3125000000000^4367 ≤ 1402200113697^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5224790229 10000000000 1402200113697 3125000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1327990189/10000000000 : ℝ)^5391 ≤ (2067932788793/25000000000000 : ℝ)^4367 := by
    have hnat : (1327990189 : ℕ)^5391*25000000000000^4367 ≤ 2067932788793^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1327990189 10000000000 2067932788793 25000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5411480703/10000000000 : ℝ)^5391 ≤ (23428932594319/50000000000000 : ℝ)^4367 := by
    have hnat : (5411480703 : ℕ)^5391*50000000000000^4367 ≤ 23428932594319^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5411480703 10000000000 23428932594319 50000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5391/1024 : ℝ)) 5391 4367 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5224790229/10000000000 : ℝ), (-1327990189/10000000000 : ℝ), (5411480703/10000000000 : ℝ)] ![(1402200113697/3125000000000 : ℝ), (2067932788793/25000000000000 : ℝ), (23428932594319/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5224790229/10000000000 : ℝ)|^5391 ≤ (1402200113697/3125000000000 : ℝ)^4367
        have hw : |(5224790229/10000000000 : ℝ)|=(5224790229/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1327990189/10000000000 : ℝ)|^5391 ≤ (2067932788793/25000000000000 : ℝ)^4367
        have hw : |(-1327990189/10000000000 : ℝ)|=(1327990189/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5411480703/10000000000 : ℝ)|^5391 ≤ (23428932594319/50000000000000 : ℝ)^4367
        have hw : |(5411480703/10000000000 : ℝ)|=(5411480703/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1721_box_2 (p : ℝ) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (326549377/625000000 : ℝ)*x 0 + (2705740439/5000000000 : ℝ)*x 1 + (-663995109/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (326549377/625000000 : ℝ)^5391 ≤ (44870401549761/100000000000000 : ℝ)^4367 := by
    have hnat : (326549377 : ℕ)^5391*100000000000000^4367 ≤ 44870401549761^4367*625000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      326549377 625000000 44870401549761 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2705740439/5000000000 : ℝ)^5391 ≤ (46857867059279/100000000000000 : ℝ)^4367 := by
    have hnat : (2705740439 : ℕ)^5391*100000000000000^4367 ≤ 46857867059279^4367*5000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2705740439 5000000000 46857867059279 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (663995109/5000000000 : ℝ)^5391 ≤ (8271731378163/100000000000000 : ℝ)^4367 := by
    have hnat : (663995109 : ℕ)^5391*100000000000000^4367 ≤ 8271731378163^4367*5000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      663995109 5000000000 8271731378163 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5391/1024 : ℝ)) 5391 4367 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(326549377/625000000 : ℝ), (2705740439/5000000000 : ℝ), (-663995109/5000000000 : ℝ)] ![(44870401549761/100000000000000 : ℝ), (46857867059279/100000000000000 : ℝ), (8271731378163/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(326549377/625000000 : ℝ)|^5391 ≤ (44870401549761/100000000000000 : ℝ)^4367
        have hw : |(326549377/625000000 : ℝ)|=(326549377/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2705740439/5000000000 : ℝ)|^5391 ≤ (46857867059279/100000000000000 : ℝ)^4367
        have hw : |(2705740439/5000000000 : ℝ)|=(2705740439/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-663995109/5000000000 : ℝ)|^5391 ≤ (8271731378163/100000000000000 : ℝ)^4367
        have hw : |(-663995109/5000000000 : ℝ)|=(663995109/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1721_box_3 (p : ℝ) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4471593407/10000000000 : ℝ)*x 0 + (3921590717/10000000000 : ℝ)*x 1 + (3921590879/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4471593407/10000000000 : ℝ)^5391 ≤ (462818439507/1250000000000 : ℝ)^4367 := by
    have hnat : (4471593407 : ℕ)^5391*1250000000000^4367 ≤ 462818439507^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4471593407 10000000000 462818439507 1250000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3921590717/10000000000 : ℝ)^5391 ≤ (15743630803787/50000000000000 : ℝ)^4367 := by
    have hnat : (3921590717 : ℕ)^5391*50000000000000^4367 ≤ 15743630803787^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3921590717 10000000000 15743630803787 50000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3921590879/10000000000 : ℝ)^5391 ≤ (31487263213309/100000000000000 : ℝ)^4367 := by
    have hnat : (3921590879 : ℕ)^5391*100000000000000^4367 ≤ 31487263213309^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3921590879 10000000000 31487263213309 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5391/1024 : ℝ)) 5391 4367 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4471593407/10000000000 : ℝ), (3921590717/10000000000 : ℝ), (3921590879/10000000000 : ℝ)] ![(462818439507/1250000000000 : ℝ), (15743630803787/50000000000000 : ℝ), (31487263213309/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4471593407/10000000000 : ℝ)|^5391 ≤ (462818439507/1250000000000 : ℝ)^4367
        have hw : |(4471593407/10000000000 : ℝ)|=(4471593407/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3921590717/10000000000 : ℝ)|^5391 ≤ (15743630803787/50000000000000 : ℝ)^4367
        have hw : |(3921590717/10000000000 : ℝ)|=(3921590717/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3921590879/10000000000 : ℝ)|^5391 ≤ (31487263213309/100000000000000 : ℝ)^4367
        have hw : |(3921590879/10000000000 : ℝ)|=(3921590879/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1721_box_4 (p : ℝ) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-852049003/5000000000 : ℝ)*x 0 + (5177842727/10000000000 : ℝ)*x 1 + (5177843483/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (852049003/5000000000 : ℝ)^5391 ≤ (562679213381/5000000000000 : ℝ)^4367 := by
    have hnat : (852049003 : ℕ)^5391*5000000000000^4367 ≤ 562679213381^4367*5000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      852049003 5000000000 562679213381 5000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5177842727/10000000000 : ℝ)^5391 ≤ (554665048249/1250000000000 : ℝ)^4367 := by
    have hnat : (5177842727 : ℕ)^5391*1250000000000^4367 ≤ 554665048249^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5177842727 10000000000 554665048249 1250000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5177843483/10000000000 : ℝ)^5391 ≤ (11093302964473/25000000000000 : ℝ)^4367 := by
    have hnat : (5177843483 : ℕ)^5391*25000000000000^4367 ≤ 11093302964473^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5177843483 10000000000 11093302964473 25000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5391/1024 : ℝ)) 5391 4367 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-852049003/5000000000 : ℝ), (5177842727/10000000000 : ℝ), (5177843483/10000000000 : ℝ)] ![(562679213381/5000000000000 : ℝ), (554665048249/1250000000000 : ℝ), (11093302964473/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-852049003/5000000000 : ℝ)|^5391 ≤ (562679213381/5000000000000 : ℝ)^4367
        have hw : |(-852049003/5000000000 : ℝ)|=(852049003/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5177842727/10000000000 : ℝ)|^5391 ≤ (554665048249/1250000000000 : ℝ)^4367
        have hw : |(5177842727/10000000000 : ℝ)|=(5177842727/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5177843483/10000000000 : ℝ)|^5391 ≤ (11093302964473/25000000000000 : ℝ)^4367
        have hw : |(5177843483/10000000000 : ℝ)|=(5177843483/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1721_box_5 (p : ℝ) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (336426663/625000000 : ℝ)*x 0 + (-89470777/625000000 : ℝ)*x 1 + (5177842433/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (336426663/625000000 : ℝ)^5391 ≤ (11637940270129/25000000000000 : ℝ)^4367 := by
    have hnat : (336426663 : ℕ)^5391*25000000000000^4367 ≤ 11637940270129^4367*625000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      336426663 625000000 11637940270129 25000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (89470777/625000000 : ℝ)^5391 ≤ (9075038157939/100000000000000 : ℝ)^4367 := by
    have hnat : (89470777 : ℕ)^5391*100000000000000^4367 ≤ 9075038157939^4367*625000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      89470777 625000000 9075038157939 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5177842433/10000000000 : ℝ)^5391 ≤ (22186600374799/50000000000000 : ℝ)^4367 := by
    have hnat : (5177842433 : ℕ)^5391*50000000000000^4367 ≤ 22186600374799^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5177842433 10000000000 22186600374799 50000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5391/1024 : ℝ)) 5391 4367 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(336426663/625000000 : ℝ), (-89470777/625000000 : ℝ), (5177842433/10000000000 : ℝ)] ![(11637940270129/25000000000000 : ℝ), (9075038157939/100000000000000 : ℝ), (22186600374799/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(336426663/625000000 : ℝ)|^5391 ≤ (11637940270129/25000000000000 : ℝ)^4367
        have hw : |(336426663/625000000 : ℝ)|=(336426663/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-89470777/625000000 : ℝ)|^5391 ≤ (9075038157939/100000000000000 : ℝ)^4367
        have hw : |(-89470777/625000000 : ℝ)|=(89470777/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5177842433/10000000000 : ℝ)|^5391 ≤ (22186600374799/50000000000000 : ℝ)^4367
        have hw : |(5177842433/10000000000 : ℝ)|=(5177842433/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1721_box_6 (p : ℝ) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (53828263/100000000 : ℝ)*x 0 + (5177842967/10000000000 : ℝ)*x 1 + (-143153213/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (53828263/100000000 : ℝ)^5391 ≤ (46551757792283/100000000000000 : ℝ)^4367 := by
    have hnat : (53828263 : ℕ)^5391*100000000000000^4367 ≤ 46551757792283^4367*100000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      53828263 100000000 46551757792283 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5177842967/10000000000 : ℝ)^5391 ≤ (44373206398959/100000000000000 : ℝ)^4367 := by
    have hnat : (5177842967 : ℕ)^5391*100000000000000^4367 ≤ 44373206398959^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5177842967 10000000000 44373206398959 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (143153213/1000000000 : ℝ)^5391 ≤ (4537517897261/50000000000000 : ℝ)^4367 := by
    have hnat : (143153213 : ℕ)^5391*50000000000000^4367 ≤ 4537517897261^4367*1000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      143153213 1000000000 4537517897261 50000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5391/1024 : ℝ)) 5391 4367 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(53828263/100000000 : ℝ), (5177842967/10000000000 : ℝ), (-143153213/1000000000 : ℝ)] ![(46551757792283/100000000000000 : ℝ), (44373206398959/100000000000000 : ℝ), (4537517897261/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(53828263/100000000 : ℝ)|^5391 ≤ (46551757792283/100000000000000 : ℝ)^4367
        have hw : |(53828263/100000000 : ℝ)|=(53828263/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5177842967/10000000000 : ℝ)|^5391 ≤ (44373206398959/100000000000000 : ℝ)^4367
        have hw : |(5177842967/10000000000 : ℝ)|=(5177842967/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-143153213/1000000000 : ℝ)|^5391 ≤ (4537517897261/50000000000000 : ℝ)^4367
        have hw : |(-143153213/1000000000 : ℝ)|=(143153213/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1721_box_7 (p : ℝ) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (230866489/625000000 : ℝ)*x 0 + (1077411199/2500000000 : ℝ)*x 1 + (4309645037/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (230866489/625000000 : ℝ)^5391 ≤ (29245647333401/100000000000000 : ℝ)^4367 := by
    have hnat : (230866489 : ℕ)^5391*100000000000000^4367 ≤ 29245647333401^4367*625000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      230866489 625000000 29245647333401 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1077411199/2500000000 : ℝ)^5391 ≤ (35377175104589/100000000000000 : ℝ)^4367 := by
    have hnat : (1077411199 : ℕ)^5391*100000000000000^4367 ≤ 35377175104589^4367*2500000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1077411199 2500000000 35377175104589 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4309645037/10000000000 : ℝ)^5391 ≤ (3537717754681/10000000000000 : ℝ)^4367 := by
    have hnat : (4309645037 : ℕ)^5391*10000000000000^4367 ≤ 3537717754681^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4309645037 10000000000 3537717754681 10000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5391/1024 : ℝ)) 5391 4367 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(230866489/625000000 : ℝ), (1077411199/2500000000 : ℝ), (4309645037/10000000000 : ℝ)] ![(29245647333401/100000000000000 : ℝ), (35377175104589/100000000000000 : ℝ), (3537717754681/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(230866489/625000000 : ℝ)|^5391 ≤ (29245647333401/100000000000000 : ℝ)^4367
        have hw : |(230866489/625000000 : ℝ)|=(230866489/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1077411199/2500000000 : ℝ)|^5391 ≤ (35377175104589/100000000000000 : ℝ)^4367
        have hw : |(1077411199/2500000000 : ℝ)|=(1077411199/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4309645037/10000000000 : ℝ)|^5391 ≤ (3537717754681/10000000000000 : ℝ)^4367
        have hw : |(4309645037/10000000000 : ℝ)|=(4309645037/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1721_box_8 (p : ℝ) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-156606161/1000000000 : ℝ)*x 0 + (2502433747/5000000000 : ℝ)*x 1 + (5453772137/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (156606161/1000000000 : ℝ)^5391 ≤ (202783611033/2000000000000 : ℝ)^4367 := by
    have hnat : (156606161 : ℕ)^5391*2000000000000^4367 ≤ 202783611033^4367*1000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      156606161 1000000000 202783611033 2000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2502433747/5000000000 : ℝ)^5391 ≤ (664851119211/1562500000000 : ℝ)^4367 := by
    have hnat : (2502433747 : ℕ)^5391*1562500000000^4367 ≤ 664851119211^4367*5000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2502433747 5000000000 664851119211 1562500000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5453772137/10000000000 : ℝ)^5391 ≤ (9462069559953/20000000000000 : ℝ)^4367 := by
    have hnat : (5453772137 : ℕ)^5391*20000000000000^4367 ≤ 9462069559953^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5453772137 10000000000 9462069559953 20000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5391/1024 : ℝ)) 5391 4367 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-156606161/1000000000 : ℝ), (2502433747/5000000000 : ℝ), (5453772137/10000000000 : ℝ)] ![(202783611033/2000000000000 : ℝ), (664851119211/1562500000000 : ℝ), (9462069559953/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-156606161/1000000000 : ℝ)|^5391 ≤ (202783611033/2000000000000 : ℝ)^4367
        have hw : |(-156606161/1000000000 : ℝ)|=(156606161/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2502433747/5000000000 : ℝ)|^5391 ≤ (664851119211/1562500000000 : ℝ)^4367
        have hw : |(2502433747/5000000000 : ℝ)|=(2502433747/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5453772137/10000000000 : ℝ)|^5391 ≤ (9462069559953/20000000000000 : ℝ)^4367
        have hw : |(5453772137/10000000000 : ℝ)|=(5453772137/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1721_box_9 (p : ℝ) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1039241189/2000000000 : ℝ)*x 0 + (-1308496081/10000000000 : ℝ)*x 1 + (5453772451/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1039241189/2000000000 : ℝ)^5391 ≤ (1114188876671/2500000000000 : ℝ)^4367 := by
    have hnat : (1039241189 : ℕ)^5391*2500000000000^4367 ≤ 1114188876671^4367*2000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1039241189 2000000000 1114188876671 2500000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1308496081/10000000000 : ℝ)^5391 ≤ (2030523440013/25000000000000 : ℝ)^4367 := by
    have hnat : (1308496081 : ℕ)^5391*25000000000000^4367 ≤ 2030523440013^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1308496081 10000000000 2030523440013 25000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5453772451/10000000000 : ℝ)^5391 ≤ (47310351162363/100000000000000 : ℝ)^4367 := by
    have hnat : (5453772451 : ℕ)^5391*100000000000000^4367 ≤ 47310351162363^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5453772451 10000000000 47310351162363 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5391/1024 : ℝ)) 5391 4367 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1039241189/2000000000 : ℝ), (-1308496081/10000000000 : ℝ), (5453772451/10000000000 : ℝ)] ![(1114188876671/2500000000000 : ℝ), (2030523440013/25000000000000 : ℝ), (47310351162363/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1039241189/2000000000 : ℝ)|^5391 ≤ (1114188876671/2500000000000 : ℝ)^4367
        have hw : |(1039241189/2000000000 : ℝ)|=(1039241189/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1308496081/10000000000 : ℝ)|^5391 ≤ (2030523440013/25000000000000 : ℝ)^4367
        have hw : |(-1308496081/10000000000 : ℝ)|=(1308496081/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5453772451/10000000000 : ℝ)|^5391 ≤ (47310351162363/100000000000000 : ℝ)^4367
        have hw : |(5453772451/10000000000 : ℝ)|=(5453772451/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1721_box_10 (p : ℝ) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2598103181/5000000000 : ℝ)*x 0 + (340860769/625000000 : ℝ)*x 1 + (-1308495709/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2598103181/5000000000 : ℝ)^5391 ≤ (11141889870521/25000000000000 : ℝ)^4367 := by
    have hnat : (2598103181 : ℕ)^5391*25000000000000^4367 ≤ 11141889870521^4367*5000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2598103181 5000000000 11141889870521 25000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (340860769/625000000 : ℝ)^5391 ≤ (47310349588153/100000000000000 : ℝ)^4367 := by
    have hnat : (340860769 : ℕ)^5391*100000000000000^4367 ≤ 47310349588153^4367*625000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      340860769 625000000 47310349588153 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1308495709/10000000000 : ℝ)^5391 ≤ (8122090909529/100000000000000 : ℝ)^4367 := by
    have hnat : (1308495709 : ℕ)^5391*100000000000000^4367 ≤ 8122090909529^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1308495709 10000000000 8122090909529 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5391/1024 : ℝ)) 5391 4367 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2598103181/5000000000 : ℝ), (340860769/625000000 : ℝ), (-1308495709/10000000000 : ℝ)] ![(11141889870521/25000000000000 : ℝ), (47310349588153/100000000000000 : ℝ), (8122090909529/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2598103181/5000000000 : ℝ)|^5391 ≤ (11141889870521/25000000000000 : ℝ)^4367
        have hw : |(2598103181/5000000000 : ℝ)|=(2598103181/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(340860769/625000000 : ℝ)|^5391 ≤ (47310349588153/100000000000000 : ℝ)^4367
        have hw : |(340860769/625000000 : ℝ)|=(340860769/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1308495709/10000000000 : ℝ)|^5391 ≤ (8122090909529/100000000000000 : ℝ)^4367
        have hw : |(-1308495709/10000000000 : ℝ)|=(1308495709/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1721_box_11 (p : ℝ) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2303705749/5000000000 : ℝ)*x 0 + (3851163523/10000000000 : ℝ)*x 1 + (240697637/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2303705749/5000000000 : ℝ)^5391 ≤ (38418677259703/100000000000000 : ℝ)^4367 := by
    have hnat : (2303705749 : ℕ)^5391*100000000000000^4367 ≤ 38418677259703^4367*5000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2303705749 5000000000 38418677259703 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3851163523/10000000000 : ℝ)^5391 ≤ (30790667931403/100000000000000 : ℝ)^4367 := by
    have hnat : (3851163523 : ℕ)^5391*100000000000000^4367 ≤ 30790667931403^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3851163523 10000000000 30790667931403 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (240697637/625000000 : ℝ)^5391 ≤ (30790654794551/100000000000000 : ℝ)^4367 := by
    have hnat : (240697637 : ℕ)^5391*100000000000000^4367 ≤ 30790654794551^4367*625000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      240697637 625000000 30790654794551 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5391/1024 : ℝ)) 5391 4367 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2303705749/5000000000 : ℝ), (3851163523/10000000000 : ℝ), (240697637/625000000 : ℝ)] ![(38418677259703/100000000000000 : ℝ), (30790667931403/100000000000000 : ℝ), (30790654794551/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2303705749/5000000000 : ℝ)|^5391 ≤ (38418677259703/100000000000000 : ℝ)^4367
        have hw : |(2303705749/5000000000 : ℝ)|=(2303705749/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3851163523/10000000000 : ℝ)|^5391 ≤ (30790667931403/100000000000000 : ℝ)^4367
        have hw : |(3851163523/10000000000 : ℝ)|=(3851163523/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(240697637/625000000 : ℝ)|^5391 ≤ (30790654794551/100000000000000 : ℝ)^4367
        have hw : |(240697637/625000000 : ℝ)|=(240697637/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1721_box_12 (p : ℝ) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-1195253647/10000000000 : ℝ)*x 0 + (1394117421/2500000000 : ℝ)*x 1 + (5152844649/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1195253647/10000000000 : ℝ)^5391 ≤ (1452671624419/20000000000000 : ℝ)^4367 := by
    have hnat : (1195253647 : ℕ)^5391*20000000000000^4367 ≤ 1452671624419^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1195253647 10000000000 1452671624419 20000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1394117421/2500000000 : ℝ)^5391 ≤ (9725550196629/20000000000000 : ℝ)^4367 := by
    have hnat : (1394117421 : ℕ)^5391*20000000000000^4367 ≤ 9725550196629^4367*2500000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1394117421 2500000000 9725550196629 20000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5152844649/10000000000 : ℝ)^5391 ≤ (44108890880041/100000000000000 : ℝ)^4367 := by
    have hnat : (5152844649 : ℕ)^5391*100000000000000^4367 ≤ 44108890880041^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5152844649 10000000000 44108890880041 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5391/1024 : ℝ)) 5391 4367 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1195253647/10000000000 : ℝ), (1394117421/2500000000 : ℝ), (5152844649/10000000000 : ℝ)] ![(1452671624419/20000000000000 : ℝ), (9725550196629/20000000000000 : ℝ), (44108890880041/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1195253647/10000000000 : ℝ)|^5391 ≤ (1452671624419/20000000000000 : ℝ)^4367
        have hw : |(-1195253647/10000000000 : ℝ)|=(1195253647/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1394117421/2500000000 : ℝ)|^5391 ≤ (9725550196629/20000000000000 : ℝ)^4367
        have hw : |(1394117421/2500000000 : ℝ)|=(1394117421/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5152844649/10000000000 : ℝ)|^5391 ≤ (44108890880041/100000000000000 : ℝ)^4367
        have hw : |(5152844649/10000000000 : ℝ)|=(5152844649/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1721_box_13 (p : ℝ) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5399767977/10000000000 : ℝ)*x 0 + (-1442176867/10000000000 : ℝ)*x 1 + (2576422379/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5399767977/10000000000 : ℝ)^5391 ≤ (4673269519641/10000000000000 : ℝ)^4367 := by
    have hnat : (5399767977 : ℕ)^5391*10000000000000^4367 ≤ 4673269519641^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5399767977 10000000000 4673269519641 10000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1442176867/10000000000 : ℝ)^5391 ≤ (4579206377923/50000000000000 : ℝ)^4367 := by
    have hnat : (1442176867 : ℕ)^5391*50000000000000^4367 ≤ 4579206377923^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1442176867 10000000000 4579206377923 50000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2576422379/5000000000 : ℝ)^5391 ≤ (44108892031879/100000000000000 : ℝ)^4367 := by
    have hnat : (2576422379 : ℕ)^5391*100000000000000^4367 ≤ 44108892031879^4367*5000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2576422379 5000000000 44108892031879 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5391/1024 : ℝ)) 5391 4367 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5399767977/10000000000 : ℝ), (-1442176867/10000000000 : ℝ), (2576422379/5000000000 : ℝ)] ![(4673269519641/10000000000000 : ℝ), (4579206377923/50000000000000 : ℝ), (44108892031879/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5399767977/10000000000 : ℝ)|^5391 ≤ (4673269519641/10000000000000 : ℝ)^4367
        have hw : |(5399767977/10000000000 : ℝ)|=(5399767977/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1442176867/10000000000 : ℝ)|^5391 ≤ (4579206377923/50000000000000 : ℝ)^4367
        have hw : |(-1442176867/10000000000 : ℝ)|=(1442176867/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2576422379/5000000000 : ℝ)|^5391 ≤ (44108892031879/100000000000000 : ℝ)^4367
        have hw : |(2576422379/5000000000 : ℝ)|=(2576422379/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1721_box_14 (p : ℝ) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5399768109/10000000000 : ℝ)*x 0 + (2576422341/5000000000 : ℝ)*x 1 + (-144217679/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5399768109/10000000000 : ℝ)^5391 ≤ (11683174151673/25000000000000 : ℝ)^4367 := by
    have hnat : (5399768109 : ℕ)^5391*25000000000000^4367 ≤ 11683174151673^4367*10000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5399768109 10000000000 11683174151673 25000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2576422341/5000000000 : ℝ)^5391 ≤ (22054445614381/50000000000000 : ℝ)^4367 := by
    have hnat : (2576422341 : ℕ)^5391*50000000000000^4367 ≤ 22054445614381^4367*5000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2576422341 5000000000 22054445614381 50000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (144217679/1000000000 : ℝ)^5391 ≤ (1831682430441/20000000000000 : ℝ)^4367 := by
    have hnat : (144217679 : ℕ)^5391*20000000000000^4367 ≤ 1831682430441^4367*1000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      144217679 1000000000 1831682430441 20000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5391/1024 : ℝ)) 5391 4367 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5399768109/10000000000 : ℝ), (2576422341/5000000000 : ℝ), (-144217679/1000000000 : ℝ)] ![(11683174151673/25000000000000 : ℝ), (22054445614381/50000000000000 : ℝ), (1831682430441/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5399768109/10000000000 : ℝ)|^5391 ≤ (11683174151673/25000000000000 : ℝ)^4367
        have hw : |(5399768109/10000000000 : ℝ)|=(5399768109/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2576422341/5000000000 : ℝ)|^5391 ≤ (22054445614381/50000000000000 : ℝ)^4367
        have hw : |(2576422341/5000000000 : ℝ)|=(2576422341/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-144217679/1000000000 : ℝ)|^5391 ≤ (1831682430441/20000000000000 : ℝ)^4367
        have hw : |(-144217679/1000000000 : ℝ)|=(144217679/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1721_box_15 (p : ℝ) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (721533321/2000000000 : ℝ)*x 0 + (870210461/2000000000 : ℝ)*x 1 + (543881523/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (721533321/2000000000 : ℝ)^5391 ≤ (28405485842277/100000000000000 : ℝ)^4367 := by
    have hnat : (721533321 : ℕ)^5391*100000000000000^4367 ≤ 28405485842277^4367*2000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      721533321 2000000000 28405485842277 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (870210461/2000000000 : ℝ)^5391 ≤ (35797257687859/100000000000000 : ℝ)^4367 := by
    have hnat : (870210461 : ℕ)^5391*100000000000000^4367 ≤ 35797257687859^4367*2000000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      870210461 2000000000 35797257687859 100000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (543881523/1250000000 : ℝ)^5391 ≤ (3579725645893/10000000000000 : ℝ)^4367 := by
    have hnat : (543881523 : ℕ)^5391*10000000000000^4367 ≤ 3579725645893^4367*1250000000^5391 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      543881523 1250000000 3579725645893 10000000000000 5391 4367 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (5391/1024 : ℝ)) 5391 4367 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(721533321/2000000000 : ℝ), (870210461/2000000000 : ℝ), (543881523/1250000000 : ℝ)] ![(28405485842277/100000000000000 : ℝ), (35797257687859/100000000000000 : ℝ), (3579725645893/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(721533321/2000000000 : ℝ)|^5391 ≤ (28405485842277/100000000000000 : ℝ)^4367
        have hw : |(721533321/2000000000 : ℝ)|=(721533321/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(870210461/2000000000 : ℝ)|^5391 ≤ (35797257687859/100000000000000 : ℝ)^4367
        have hw : |(870210461/2000000000 : ℝ)|=(870210461/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(543881523/1250000000 : ℝ)|^5391 ≤ (3579725645893/10000000000000 : ℝ)^4367
        have hw : |(543881523/1250000000 : ℝ)|=(543881523/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1721_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (24825557/12500000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (8507/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5047/50000 : ℝ)*pair X i i ≤ pair X i h) :
    -(16713/25000 : ℝ) ≤ X 0 0 ∧ X 0 0 ≤ -(58659/100000 : ℝ) ∧ (81831/100000 : ℝ) ≤ X 0 1 ∧ X 0 1 ≤ (90577/100000 : ℝ) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (8507/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (5047/50000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (8507/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (5047/50000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (8507/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (5047/50000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (8507/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (5047/50000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (8507/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (5047/50000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (8507/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (5047/50000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (5047/50000 : ℝ) ^ (5383/1024 : ℝ) ≤ (581465786722349/100000000000000000000 : ℝ) := by
    have hpowers : (5047/50000 : ℝ)^5383 ≤ (581465786722349/100000000000000000000 : ℝ)^1024 := by
      have hnat : (5047 : ℕ)^5383*100000000000000000000^1024 ≤ 581465786722349^1024*50000^5383 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5047 50000 581465786722349 100000000000000000000 5383 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (5047/50000 : ℝ)) (X := (581465786722349/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 5383 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (8507/50000 : ℝ) ^ (5383/1024 : ℝ) ≤ (4523197953149101/50000000000000000000 : ℝ) := by
    have hpowers : (8507/50000 : ℝ)^5383 ≤ (4523197953149101/50000000000000000000 : ℝ)^1024 := by
      have hnat : (8507 : ℕ)^5383*50000000000000000000^1024 ≤ 4523197953149101^1024*50000^5383 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        8507 50000 4523197953149101 50000000000000000000 5383 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (8507/50000 : ℝ)) (X := (4523197953149101/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 5383 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (50000581465786722349/50000000000000000000 : ℝ) ≤ (2000004424433677/2000000000000000 : ℝ) ^ (5383/1024 : ℝ) := by
    have hpowers : (50000581465786722349/50000000000000000000 : ℝ)^1024 ≤ (2000004424433677/2000000000000000 : ℝ)^5383 := by
      have hnat : (50000581465786722349 : ℕ)^1024*2000000000000000^5383 ≤ 2000004424433677^5383*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50000581465786722349 50000000000000000000 2000004424433677 2000000000000000 1024 5383 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2000004424433677/2000000000000000 : ℝ)) (X := (50000581465786722349/50000000000000000000 : ℝ)) (by norm_num) 5383 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (100009627861693020551/100000000000000000000 : ℝ) ≤ (10000183142226951/10000000000000000 : ℝ) ^ (5383/1024 : ℝ) := by
    have hpowers : (100009627861693020551/100000000000000000000 : ℝ)^1024 ≤ (10000183142226951/10000000000000000 : ℝ)^5383 := by
      have hnat : (100009627861693020551 : ℕ)^1024*10000000000000000^5383 ≤ 10000183142226951^5383*100000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100009627861693020551 100000000000000000000 10000183142226951 10000000000000000 1024 5383 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000183142226951/10000000000000000 : ℝ)) (X := (100009627861693020551/100000000000000000000 : ℝ)) (by norm_num) 5383 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (25004523197953149101/25000000000000000000 : ℝ) ≤ (10000344162285517/10000000000000000 : ℝ) ^ (5383/1024 : ℝ) := by
    have hpowers : (25004523197953149101/25000000000000000000 : ℝ)^1024 ≤ (10000344162285517/10000000000000000 : ℝ)^5383 := by
      have hnat : (25004523197953149101 : ℕ)^1024*10000000000000000^5383 ≤ 10000344162285517^5383*25000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25004523197953149101 25000000000000000000 10000344162285517 10000000000000000 1024 5383 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000344162285517/10000000000000000 : ℝ)) (X := (25004523197953149101/25000000000000000000 : ℝ)) (by norm_num) 5383 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(581465786722349/100000000000000000000 : ℝ) ≤ ((2162403200389465431/2162500000000000000 : ℝ)+2*(80510029283/346000000000000 : ℝ)*(5047/50000 : ℝ))^(5383/1024 : ℝ) := by
    rw [show (2162403200389465431/2162500000000000000 : ℝ)+2*(80510029283/346000000000000 : ℝ)*(5047/50000 : ℝ)=(2000004424433677/2000000000000000 : ℝ) by norm_num, show 1+2*(581465786722349/100000000000000000000 : ℝ)=(50000581465786722349/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(4523197953149101/50000000000000000000 : ℝ)+(581465786722349/100000000000000000000 : ℝ) ≤ ((2162403200389465431/2162500000000000000 : ℝ)+(80510029283/346000000000000 : ℝ)*((8507/50000 : ℝ)+(5047/50000 : ℝ)))^(5383/1024 : ℝ) := by
    rw [show (2162403200389465431/2162500000000000000 : ℝ)+(80510029283/346000000000000 : ℝ)*((8507/50000 : ℝ)+(5047/50000 : ℝ))=(10000183142226951/10000000000000000 : ℝ) by norm_num, show 1+(4523197953149101/50000000000000000000 : ℝ)+(581465786722349/100000000000000000000 : ℝ)=(100009627861693020551/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(4523197953149101/50000000000000000000 : ℝ) ≤ ((2162403200389465431/2162500000000000000 : ℝ)+2*(80510029283/346000000000000 : ℝ)*(8507/50000 : ℝ))^(5383/1024 : ℝ) := by
    rw [show (2162403200389465431/2162500000000000000 : ℝ)+2*(80510029283/346000000000000 : ℝ)*(8507/50000 : ℝ)=(10000344162285517/10000000000000000 : ℝ) by norm_num, show 1+2*(4523197953149101/50000000000000000000 : ℝ)=(25004523197953149101/25000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (2162403200389465431/2162500000000000000 : ℝ)*(X 1 0+X 2 0)+(80510029283/346000000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (5383/1024 : ℝ)) (lo := (5047/50000 : ℝ)) (hi := (8507/50000 : ℝ)) (c := (2162403200389465431/2162500000000000000 : ℝ)) (alpha := (80510029283/346000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (2162403200389465431/2162500000000000000 : ℝ)*(X 0 1+X 2 1)+(80510029283/346000000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (5383/1024 : ℝ)) (lo := (5047/50000 : ℝ)) (hi := (8507/50000 : ℝ)) (c := (2162403200389465431/2162500000000000000 : ℝ)) (alpha := (80510029283/346000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (2162403200389465431/2162500000000000000 : ℝ)*(X 0 2+X 1 2)+(80510029283/346000000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (5383/1024 : ℝ)) (lo := (5047/50000 : ℝ)) (hi := (8507/50000 : ℝ)) (c := (2162403200389465431/2162500000000000000 : ℝ)) (alpha := (80510029283/346000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-212594343/2000000000 : ℝ)*X 0 0+(1082296143/2000000000 : ℝ)*X 0 1+(135287019/250000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1721_box_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5224790229/10000000000 : ℝ)*X 1 0+(-1327990189/10000000000 : ℝ)*X 1 1+(5411480703/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1721_box_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((326549377/625000000 : ℝ)*X 2 0+(2705740439/5000000000 : ℝ)*X 2 1+(-663995109/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1721_box_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((4471593407/10000000000 : ℝ)*X 0 0+(3921590717/10000000000 : ℝ)*X 0 1+(3921590879/10000000000 : ℝ)*X 0 2+(4471593407/10000000000 : ℝ)*X 1 0+(3921590717/10000000000 : ℝ)*X 1 1+(3921590879/10000000000 : ℝ)*X 1 2+(4471593407/10000000000 : ℝ)*X 2 0+(3921590717/10000000000 : ℝ)*X 2 1+(3921590879/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1721_box_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-852049003/5000000000 : ℝ)*X 0 0+(5177842727/10000000000 : ℝ)*X 0 1+(5177843483/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1721_box_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((336426663/625000000 : ℝ)*X 1 0+(-89470777/625000000 : ℝ)*X 1 1+(5177842433/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1721_box_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((53828263/100000000 : ℝ)*X 2 0+(5177842967/10000000000 : ℝ)*X 2 1+(-143153213/1000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1721_box_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((230866489/625000000 : ℝ)*X 0 0+(1077411199/2500000000 : ℝ)*X 0 1+(4309645037/10000000000 : ℝ)*X 0 2+(230866489/625000000 : ℝ)*X 1 0+(1077411199/2500000000 : ℝ)*X 1 1+(4309645037/10000000000 : ℝ)*X 1 2+(230866489/625000000 : ℝ)*X 2 0+(1077411199/2500000000 : ℝ)*X 2 1+(4309645037/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1721_box_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp8 : ((-156606161/1000000000 : ℝ)*X 0 0+(2502433747/5000000000 : ℝ)*X 0 1+(5453772137/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1721_box_8 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp9 : ((1039241189/2000000000 : ℝ)*X 1 0+(-1308496081/10000000000 : ℝ)*X 1 1+(5453772451/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1721_box_9 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp10 : ((2598103181/5000000000 : ℝ)*X 2 0+(340860769/625000000 : ℝ)*X 2 1+(-1308495709/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1721_box_10 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp11 : ((2303705749/5000000000 : ℝ)*X 0 0+(3851163523/10000000000 : ℝ)*X 0 1+(240697637/625000000 : ℝ)*X 0 2+(2303705749/5000000000 : ℝ)*X 1 0+(3851163523/10000000000 : ℝ)*X 1 1+(240697637/625000000 : ℝ)*X 1 2+(2303705749/5000000000 : ℝ)*X 2 0+(3851163523/10000000000 : ℝ)*X 2 1+(240697637/625000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1721_box_11 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp12 : ((-1195253647/10000000000 : ℝ)*X 0 0+(1394117421/2500000000 : ℝ)*X 0 1+(5152844649/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1721_box_12 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp13 : ((5399767977/10000000000 : ℝ)*X 1 0+(-1442176867/10000000000 : ℝ)*X 1 1+(2576422379/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1721_box_13 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp14 : ((5399768109/10000000000 : ℝ)*X 2 0+(2576422341/5000000000 : ℝ)*X 2 1+(-144217679/1000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1721_box_14 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp15 : ((721533321/2000000000 : ℝ)*X 0 0+(870210461/2000000000 : ℝ)*X 0 1+(543881523/1250000000 : ℝ)*X 0 2+(721533321/2000000000 : ℝ)*X 1 0+(870210461/2000000000 : ℝ)*X 1 1+(543881523/1250000000 : ℝ)*X 1 2+(721533321/2000000000 : ℝ)*X 2 0+(870210461/2000000000 : ℝ)*X 2 1+(543881523/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1721_box_15 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  refine ⟨?_,?_,?_,?_⟩
  ·
    have hcertificate_margin : (-16713/25000 : ℝ) ≤ (-36140752706179980476568997216893/54062500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (58239853/100000000000000 : ℝ)*(upper1) + (7090869/25000000000000 : ℝ)*(lower4) + (114605321/100000000000000 : ℝ)*(upper5) + (692202509653299/50000000000000 : ℝ)*(major0) + (692202509653299/50000000000000 : ℝ)*(major1) + (692202509653299/50000000000000 : ℝ)*(major2) + (6807289887/100000000000000 : ℝ)*(sp1) + (90418981/2000000000000 : ℝ)*(sp2) + (323149253/25000000000000 : ℝ)*(sp3) + (41880517494503/2000000000000 : ℝ)*(sp4) + (1047010051467793/50000000000000 : ℝ)*(sp5) + (2094022389276423/100000000000000 : ℝ)*(sp6) + (139413030304953/20000000000000 : ℝ)*(sp7) + (1035500323/100000000000000 : ℝ)*(sp12) + (43566652757611/6250000000000 : ℝ)*(f.failure) + (2094026910225473/100000000000000 : ℝ)*(f.sum) + (26920055885333/8650000000000000000000000000 : ℝ)*base66 + (48549209651786881/108125000000000000000000000000000 : ℝ)*base68 + (174191692709286881/108125000000000000000000000000000 : ℝ)*base70 + (7266523275088119/108125000000000000000000000000000 : ℝ)*base71 + (39509649824233/8650000000000000000000000000 : ℝ)*base74 + (988594839213036881/108125000000000000000000000000000 : ℝ)*base76 + (48440351348036881/108125000000000000000000000000000 : ℝ)*base78 + (221380424156338119/108125000000000000000000000000000 : ℝ)*base79 + (64133295275333/8650000000000000000000000000 : ℝ)*base82 + (623173/78125000000000000000 : ℝ)*base90 + (623173/78125000000000000000 : ℝ)*base92 + (623173/78125000000000000000 : ℝ)*base94 + (1/100000000000000 : ℝ)*base95 + hcertificate_margin
  ·
    have hcertificate_margin : (58659/100000 : ℝ) ≤ (63428116953712813496646662283897/108125000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (17181181/25000000000000 : ℝ)*(upper2) + (14018437/50000000000000 : ℝ)*(upper3) + (39232471/100000000000000 : ℝ)*(upper4) + (4832139/20000000000000 : ℝ)*(upper5) + (1492407242599829/100000000000000 : ℝ)*(major0) + (1492407242599829/100000000000000 : ℝ)*(major1) + (1492407242599829/100000000000000 : ℝ)*(major2) + (4323853089089/195312500000 : ℝ)*(sp0) + (2213808491217247/100000000000000 : ℝ)*(sp1) + (276726678868567/12500000000000 : ℝ)*(sp2) + (150289401623479/20000000000000 : ℝ)*(sp3) + (5038441897/100000000000000 : ℝ)*(sp9) + (98710609/100000000000000 : ℝ)*(sp10) + (748045577/100000000000000 : ℝ)*(sp12) + (150289401623479/20000000000000 : ℝ)*(f.failure) + (276726691207393/12500000000000 : ℝ)*(f.sum) + (80989968352807/17300000000000000000000000000 : ℝ)*base65 + (723474185482944951/216250000000000000000000000000000 : ℝ)*base68 + (64821742251694951/216250000000000000000000000000000 : ℝ)*base70 + (814448025429555049/216250000000000000000000000000000 : ℝ)*base71 + (32076094144893/17300000000000000000000000000 : ℝ)*base74 + (518070393929555049/216250000000000000000000000000000 : ℝ)*base75 + (1890867669677944951/216250000000000000000000000000000 : ℝ)*base78 + (558289234717944951/216250000000000000000000000000000 : ℝ)*base80 + (37286254227807/17300000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base83 + (1/100000000000000 : ℝ)*base87 + (2047197/250000000000000000000 : ℝ)*base90 + (2047197/250000000000000000000 : ℝ)*base92 + (2047197/250000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (81831/100000 : ℝ) ≤ (88482746229376867599575782626939/108125000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (32513047/50000000000000 : ℝ)*(upper0) + (76225523/100000000000000 : ℝ)*(upper1) + (4120293/10000000000000 : ℝ)*(upper3) + (71582991/50000000000000 : ℝ)*(upper4) + (1506812149340423/100000000000000 : ℝ)*(major0) + (1506812149340423/100000000000000 : ℝ)*(major1) + (1506812149340423/100000000000000 : ℝ)*(major2) + (24820607307/100000000000000 : ℝ)*(sp1) + (1325287529/3125000000000 : ℝ)*(sp2) + (4261229043/50000000000000 : ℝ)*(sp3) + (1113823154718089/50000000000000 : ℝ)*(sp8) + (222762148882887/10000000000000 : ℝ)*(sp9) + (8910415600941/400000000000 : ℝ)*(sp10) + (37934577443693/5000000000000 : ℝ)*(sp11) + (379350035665973/50000000000000 : ℝ)*(f.failure) + (1113823154718089/50000000000000 : ℝ)*(f.sum) + (32931389262109/17300000000000000000000000000 : ℝ)*base65 + (264944630873848563/216250000000000000000000000000000 : ℝ)*base67 + (1341939211123651437/216250000000000000000000000000000 : ℝ)*base70 + (1366236170307598563/216250000000000000000000000000000 : ℝ)*base71 + (68288700610991/17300000000000000000000000000 : ℝ)*base74 + (536318175204901437/216250000000000000000000000000000 : ℝ)*base76 + (1273089617866151437/216250000000000000000000000000000 : ℝ)*base78 + (1016676748371151437/216250000000000000000000000000000 : ℝ)*base80 + (15038354638709/17300000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base86 + (1921961/625000000000000000000 : ℝ)*base89 + (1921961/625000000000000000000 : ℝ)*base91 + (1921961/625000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (-90577/100000 : ℝ) ≤ (-12241769673535232768432385007551/13515625000000000000000000000000 : ℝ) := by norm_num
    linear_combination (15635077/100000000000000 : ℝ)*(lower0) + (4652669/20000000000000 : ℝ)*(lower1) + (16423897/50000000000000 : ℝ)*(lower2) + (778619535403389/50000000000000 : ℝ)*(major0) + (778619535403389/50000000000000 : ℝ)*(major1) + (778619535403389/50000000000000 : ℝ)*(major2) + (1244160439/100000000000000 : ℝ)*(sp0) + (594285567/5000000000000 : ℝ)*(sp5) + (1361120301/12500000000000 : ℝ)*(sp6) + (1245229351/100000000000000 : ℝ)*(sp7) + (73768057638591/3125000000000 : ℝ)*(sp12) + (2360567202884011/100000000000000 : ℝ)*(sp13) + (147535512477059/6250000000000 : ℝ)*(sp14) + (784089455538601/100000000000000 : ℝ)*(sp15) + (784090700767951/100000000000000 : ℝ)*(f.failure) + (295072386074419/12500000000000 : ℝ)*(f.sum) + (29913671671913/8650000000000000000000000000 : ℝ)*base66 + (1053421515805039409/108125000000000000000000000000000 : ℝ)*base67 + (561182377076914409/108125000000000000000000000000000 : ℝ)*base69 + (436147362651289409/108125000000000000000000000000000 : ℝ)*base71 + (10500212016513/8650000000000000000000000000 : ℝ)*base74 + (293571376958164409/108125000000000000000000000000000 : ℝ)*base75 + (148621055734335591/108125000000000000000000000000000 : ℝ)*base78 + (497772909165664409/108125000000000000000000000000000 : ℝ)*base79 + (55119649629063/8650000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base84 + (1/100000000000000 : ℝ)*base86 + (13676293/1250000000000000000000 : ℝ)*base90 + (13676293/1250000000000000000000 : ℝ)*base92 + (13676293/1250000000000000000000 : ℝ)*base94 + (1/100000000000000 : ℝ)*base95 + hcertificate_margin
theorem rectangle_w1721_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (24825557/12500000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (8507/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5047/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(16713/25000 : ℝ) ≤ X j i ∧ X j i ≤ -(58659/100000 : ℝ) else (81831/100000 : ℝ) ≤ X j i ∧ X j i ≤ (90577/100000 : ℝ) := by
  exact frame_box_of_interval_base (base_rectangle_w1721_box p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1721_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (24825557/12500000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (8511/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10087/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(16713/25000 : ℝ) ≤ X j i ∧ X j i ≤ -(58659/100000 : ℝ) else (81831/100000 : ℝ) ≤ X j i ∧ X j i ≤ (90577/100000 : ℝ) := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1721_s3 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_w1721_box p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  exact h1
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (5383/1024 : ℝ) ≤ p) (hpb : p ≤ (5391/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (24825557/12500000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (8511/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10087/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(16713/25000 : ℝ) ≤ X j i ∧ X j i ≤ -(58659/100000 : ℝ) else (81831/100000 : ℝ) ≤ X j i ∧ X j i ≤ (90577/100000 : ℝ) := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1721_b1 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution

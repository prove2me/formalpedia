-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1394_b1
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T21:43:54.214991+00:00
-- url     : https://prove2.me/submissions/b59c8bcb-84b9-46a8-892d-a5220645f816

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
theorem support_rectangle_w1394_s3_0 (p : ℝ) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-499647173/2500000000 : ℝ)*x 0 + (2710492301/5000000000 : ℝ)*x 1 + (5235962147/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (499647173/2500000000 : ℝ)^2177 ≤ (2436243116991/20000000000000 : ℝ)^1665 := by
    have hnat : (499647173 : ℕ)^2177*20000000000000^1665 ≤ 2436243116991^1665*2500000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      499647173 2500000000 2436243116991 20000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2710492301/5000000000 : ℝ)^2177 ≤ (8981217447107/20000000000000 : ℝ)^1665 := by
    have hnat : (2710492301 : ℕ)^2177*20000000000000^1665 ≤ 8981217447107^1665*5000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2710492301 5000000000 8981217447107 20000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5235962147/10000000000 : ℝ)^2177 ≤ (42912697156811/100000000000000 : ℝ)^1665 := by
    have hnat : (5235962147 : ℕ)^2177*100000000000000^1665 ≤ 42912697156811^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5235962147 10000000000 42912697156811 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2177/512 : ℝ)) 2177 1665 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-499647173/2500000000 : ℝ), (2710492301/5000000000 : ℝ), (5235962147/10000000000 : ℝ)] ![(2436243116991/20000000000000 : ℝ), (8981217447107/20000000000000 : ℝ), (42912697156811/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-499647173/2500000000 : ℝ)|^2177 ≤ (2436243116991/20000000000000 : ℝ)^1665
        have hw : |(-499647173/2500000000 : ℝ)|=(499647173/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2710492301/5000000000 : ℝ)|^2177 ≤ (8981217447107/20000000000000 : ℝ)^1665
        have hw : |(2710492301/5000000000 : ℝ)|=(2710492301/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5235962147/10000000000 : ℝ)|^2177 ≤ (42912697156811/100000000000000 : ℝ)^1665
        have hw : |(5235962147/10000000000 : ℝ)|=(5235962147/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1394_s3_1 (p : ℝ) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ)) (x : Fin 3 → ℝ) :
    (2675427893/5000000000 : ℝ)*x 0 + (-2093034243/10000000000 : ℝ)*x 1 + (5235961653/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2675427893/5000000000 : ℝ)^2177 ≤ (5518504087499/12500000000000 : ℝ)^1665 := by
    have hnat : (2675427893 : ℕ)^2177*12500000000000^1665 ≤ 5518504087499^1665*5000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2675427893 5000000000 5518504087499 12500000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2093034243/10000000000 : ℝ)^2177 ≤ (3234818853517/25000000000000 : ℝ)^1665 := by
    have hnat : (2093034243 : ℕ)^2177*25000000000000^1665 ≤ 3234818853517^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2093034243 10000000000 3234818853517 25000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5235961653/10000000000 : ℝ)^2177 ≤ (42912691863097/100000000000000 : ℝ)^1665 := by
    have hnat : (5235961653 : ℕ)^2177*100000000000000^1665 ≤ 42912691863097^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5235961653 10000000000 42912691863097 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2177/512 : ℝ)) 2177 1665 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2675427893/5000000000 : ℝ), (-2093034243/10000000000 : ℝ), (5235961653/10000000000 : ℝ)] ![(5518504087499/12500000000000 : ℝ), (3234818853517/25000000000000 : ℝ), (42912691863097/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2675427893/5000000000 : ℝ)|^2177 ≤ (5518504087499/12500000000000 : ℝ)^1665
        have hw : |(2675427893/5000000000 : ℝ)|=(2675427893/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2093034243/10000000000 : ℝ)|^2177 ≤ (3234818853517/25000000000000 : ℝ)^1665
        have hw : |(-2093034243/10000000000 : ℝ)|=(2093034243/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5235961653/10000000000 : ℝ)|^2177 ≤ (42912691863097/100000000000000 : ℝ)^1665
        have hw : |(5235961653/10000000000 : ℝ)|=(5235961653/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1394_s3_2 (p : ℝ) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ)) (x : Fin 3 → ℝ) :
    (2675427499/5000000000 : ℝ)*x 0 + (1047192503/2000000000 : ℝ)*x 1 + (-2093034153/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2675427499/5000000000 : ℝ)^2177 ≤ (44148024199217/100000000000000 : ℝ)^1665 := by
    have hnat : (2675427499 : ℕ)^2177*100000000000000^1665 ≤ 44148024199217^1665*5000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2675427499 5000000000 44148024199217 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1047192503/2000000000 : ℝ)^2177 ≤ (21456350550153/50000000000000 : ℝ)^1665 := by
    have hnat : (1047192503 : ℕ)^2177*50000000000000^1665 ≤ 21456350550153^1665*2000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1047192503 2000000000 21456350550153 50000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2093034153/10000000000 : ℝ)^2177 ≤ (12939274686589/100000000000000 : ℝ)^1665 := by
    have hnat : (2093034153 : ℕ)^2177*100000000000000^1665 ≤ 12939274686589^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2093034153 10000000000 12939274686589 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2177/512 : ℝ)) 2177 1665 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2675427499/5000000000 : ℝ), (1047192503/2000000000 : ℝ), (-2093034153/10000000000 : ℝ)] ![(44148024199217/100000000000000 : ℝ), (21456350550153/50000000000000 : ℝ), (12939274686589/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2675427499/5000000000 : ℝ)|^2177 ≤ (44148024199217/100000000000000 : ℝ)^1665
        have hw : |(2675427499/5000000000 : ℝ)|=(2675427499/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1047192503/2000000000 : ℝ)|^2177 ≤ (21456350550153/50000000000000 : ℝ)^1665
        have hw : |(1047192503/2000000000 : ℝ)|=(1047192503/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2093034153/10000000000 : ℝ)|^2177 ≤ (12939274686589/100000000000000 : ℝ)^1665
        have hw : |(-2093034153/10000000000 : ℝ)|=(2093034153/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1394_s3_3 (p : ℝ) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ)) (x : Fin 3 → ℝ) :
    (86248253/200000000 : ℝ)*x 0 + (4118976411/10000000000 : ℝ)*x 1 + (225705713/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (86248253/200000000 : ℝ)^2177 ≤ (33296153476029/100000000000000 : ℝ)^1665 := by
    have hnat : (86248253 : ℕ)^2177*100000000000000^1665 ≤ 33296153476029^1665*200000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      86248253 200000000 33296153476029 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4118976411/10000000000 : ℝ)^2177 ≤ (31356972422797/100000000000000 : ℝ)^1665 := by
    have hnat : (4118976411 : ℕ)^2177*100000000000000^1665 ≤ 31356972422797^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4118976411 10000000000 31356972422797 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (225705713/500000000 : ℝ)^2177 ≤ (35346874076191/100000000000000 : ℝ)^1665 := by
    have hnat : (225705713 : ℕ)^2177*100000000000000^1665 ≤ 35346874076191^1665*500000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      225705713 500000000 35346874076191 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2177/512 : ℝ)) 2177 1665 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(86248253/200000000 : ℝ), (4118976411/10000000000 : ℝ), (225705713/500000000 : ℝ)] ![(33296153476029/100000000000000 : ℝ), (31356972422797/100000000000000 : ℝ), (35346874076191/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(86248253/200000000 : ℝ)|^2177 ≤ (33296153476029/100000000000000 : ℝ)^1665
        have hw : |(86248253/200000000 : ℝ)|=(86248253/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4118976411/10000000000 : ℝ)|^2177 ≤ (31356972422797/100000000000000 : ℝ)^1665
        have hw : |(4118976411/10000000000 : ℝ)|=(4118976411/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(225705713/500000000 : ℝ)|^2177 ≤ (35346874076191/100000000000000 : ℝ)^1665
        have hw : |(225705713/500000000 : ℝ)|=(225705713/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1394_s3_4 (p : ℝ) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-999302559/5000000000 : ℝ)*x 0 + (5236712499/10000000000 : ℝ)*x 1 + (2710115051/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (999302559/5000000000 : ℝ)^2177 ≤ (2436269297239/20000000000000 : ℝ)^1665 := by
    have hnat : (999302559 : ℕ)^2177*20000000000000^1665 ≤ 2436269297239^1665*5000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      999302559 5000000000 2436269297239 20000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5236712499/10000000000 : ℝ)^2177 ≤ (2682546132551/6250000000000 : ℝ)^1665 := by
    have hnat : (5236712499 : ℕ)^2177*6250000000000^1665 ≤ 2682546132551^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5236712499 10000000000 2682546132551 6250000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2710115051/5000000000 : ℝ)^2177 ≤ (2244895768527/5000000000000 : ℝ)^1665 := by
    have hnat : (2710115051 : ℕ)^2177*5000000000000^1665 ≤ 2244895768527^1665*5000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2710115051 5000000000 2244895768527 5000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2177/512 : ℝ)) 2177 1665 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-999302559/5000000000 : ℝ), (5236712499/10000000000 : ℝ), (2710115051/5000000000 : ℝ)] ![(2436269297239/20000000000000 : ℝ), (2682546132551/6250000000000 : ℝ), (2244895768527/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-999302559/5000000000 : ℝ)|^2177 ≤ (2436269297239/20000000000000 : ℝ)^1665
        have hw : |(-999302559/5000000000 : ℝ)|=(999302559/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5236712499/10000000000 : ℝ)|^2177 ≤ (2682546132551/6250000000000 : ℝ)^1665
        have hw : |(5236712499/10000000000 : ℝ)|=(5236712499/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2710115051/5000000000 : ℝ)|^2177 ≤ (2244895768527/5000000000000 : ℝ)^1665
        have hw : |(2710115051/5000000000 : ℝ)|=(2710115051/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1394_s3_5 (p : ℝ) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ)) (x : Fin 3 → ℝ) :
    (2651462401/5000000000 : ℝ)*x 0 + (-954382819/5000000000 : ℝ)*x 1 + (2710115307/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2651462401/5000000000 : ℝ)^2177 ≤ (21815838574847/50000000000000 : ℝ)^1665 := by
    have hnat : (2651462401 : ℕ)^2177*50000000000000^1665 ≤ 21815838574847^1665*5000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2651462401 5000000000 21815838574847 50000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (954382819/5000000000 : ℝ)^2177 ≤ (2867600477659/25000000000000 : ℝ)^1665 := by
    have hnat : (954382819 : ℕ)^2177*25000000000000^1665 ≤ 2867600477659^1665*5000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      954382819 5000000000 2867600477659 25000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2710115307/5000000000 : ℝ)^2177 ≤ (44897920915809/100000000000000 : ℝ)^1665 := by
    have hnat : (2710115307 : ℕ)^2177*100000000000000^1665 ≤ 44897920915809^1665*5000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2710115307 5000000000 44897920915809 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2177/512 : ℝ)) 2177 1665 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2651462401/5000000000 : ℝ), (-954382819/5000000000 : ℝ), (2710115307/5000000000 : ℝ)] ![(21815838574847/50000000000000 : ℝ), (2867600477659/25000000000000 : ℝ), (44897920915809/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2651462401/5000000000 : ℝ)|^2177 ≤ (21815838574847/50000000000000 : ℝ)^1665
        have hw : |(2651462401/5000000000 : ℝ)|=(2651462401/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-954382819/5000000000 : ℝ)|^2177 ≤ (2867600477659/25000000000000 : ℝ)^1665
        have hw : |(-954382819/5000000000 : ℝ)|=(954382819/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2710115307/5000000000 : ℝ)|^2177 ≤ (44897920915809/100000000000000 : ℝ)^1665
        have hw : |(2710115307/5000000000 : ℝ)|=(2710115307/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1394_s3_6 (p : ℝ) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ)) (x : Fin 3 → ℝ) :
    (1060585179/2000000000 : ℝ)*x 0 + (5420229759/10000000000 : ℝ)*x 1 + (-954382661/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1060585179/2000000000 : ℝ)^2177 ≤ (10907922227041/25000000000000 : ℝ)^1665 := by
    have hnat : (1060585179 : ℕ)^2177*25000000000000^1665 ≤ 10907922227041^1665*2000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1060585179 2000000000 10907922227041 25000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5420229759/10000000000 : ℝ)^2177 ≤ (44897911655643/100000000000000 : ℝ)^1665 := by
    have hnat : (5420229759 : ℕ)^2177*100000000000000^1665 ≤ 44897911655643^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5420229759 10000000000 44897911655643 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (954382661/5000000000 : ℝ)^2177 ≤ (11470399427747/100000000000000 : ℝ)^1665 := by
    have hnat : (954382661 : ℕ)^2177*100000000000000^1665 ≤ 11470399427747^1665*5000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      954382661 5000000000 11470399427747 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2177/512 : ℝ)) 2177 1665 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1060585179/2000000000 : ℝ), (5420229759/10000000000 : ℝ), (-954382661/5000000000 : ℝ)] ![(10907922227041/25000000000000 : ℝ), (44897911655643/100000000000000 : ℝ), (11470399427747/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1060585179/2000000000 : ℝ)|^2177 ≤ (10907922227041/25000000000000 : ℝ)^1665
        have hw : |(1060585179/2000000000 : ℝ)|=(1060585179/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5420229759/10000000000 : ℝ)|^2177 ≤ (44897911655643/100000000000000 : ℝ)^1665
        have hw : |(5420229759/10000000000 : ℝ)|=(5420229759/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-954382661/5000000000 : ℝ)|^2177 ≤ (11470399427747/100000000000000 : ℝ)^1665
        have hw : |(-954382661/5000000000 : ℝ)|=(954382661/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1394_s3_7 (p : ℝ) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ)) (x : Fin 3 → ℝ) :
    (1078112593/2500000000 : ℝ)*x 0 + (4512511679/10000000000 : ℝ)*x 1 + (4120586333/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1078112593/2500000000 : ℝ)^2177 ≤ (16648267145161/50000000000000 : ℝ)^1665 := by
    have hnat : (1078112593 : ℕ)^2177*50000000000000^1665 ≤ 16648267145161^1665*2500000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1078112593 2500000000 16648267145161 50000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4512511679/10000000000 : ℝ)^2177 ≤ (35330467463071/100000000000000 : ℝ)^1665 := by
    have hnat : (4512511679 : ℕ)^2177*100000000000000^1665 ≤ 35330467463071^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4512511679 10000000000 35330467463071 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4120586333/10000000000 : ℝ)^2177 ≤ (3137299823103/10000000000000 : ℝ)^1665 := by
    have hnat : (4120586333 : ℕ)^2177*10000000000000^1665 ≤ 3137299823103^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4120586333 10000000000 3137299823103 10000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2177/512 : ℝ)) 2177 1665 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1078112593/2500000000 : ℝ), (4512511679/10000000000 : ℝ), (4120586333/10000000000 : ℝ)] ![(16648267145161/50000000000000 : ℝ), (35330467463071/100000000000000 : ℝ), (3137299823103/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1078112593/2500000000 : ℝ)|^2177 ≤ (16648267145161/50000000000000 : ℝ)^1665
        have hw : |(1078112593/2500000000 : ℝ)|=(1078112593/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4512511679/10000000000 : ℝ)|^2177 ≤ (35330467463071/100000000000000 : ℝ)^1665
        have hw : |(4512511679/10000000000 : ℝ)|=(4512511679/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4120586333/10000000000 : ℝ)|^2177 ≤ (3137299823103/10000000000000 : ℝ)^1665
        have hw : |(4120586333/10000000000 : ℝ)|=(4120586333/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1394_s3_8 (p : ℝ) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-1647893/200000000 : ℝ)*x 0 + (5713296001/10000000000 : ℝ)*x 1 + (1509734957/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1647893/200000000 : ℝ)^2177 ≤ (94187293561/50000000000000 : ℝ)^1665 := by
    have hnat : (1647893 : ℕ)^2177*50000000000000^1665 ≤ 94187293561^1665*200000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1647893 200000000 94187293561 50000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5713296001/10000000000 : ℝ)^2177 ≤ (24049030447303/50000000000000 : ℝ)^1665 := by
    have hnat : (5713296001 : ℕ)^2177*50000000000000^1665 ≤ 24049030447303^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5713296001 10000000000 24049030447303 50000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1509734957/2500000000 : ℝ)^2177 ≤ (51713564511337/100000000000000 : ℝ)^1665 := by
    have hnat : (1509734957 : ℕ)^2177*100000000000000^1665 ≤ 51713564511337^1665*2500000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1509734957 2500000000 51713564511337 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2177/512 : ℝ)) 2177 1665 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1647893/200000000 : ℝ), (5713296001/10000000000 : ℝ), (1509734957/2500000000 : ℝ)] ![(94187293561/50000000000000 : ℝ), (24049030447303/50000000000000 : ℝ), (51713564511337/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1647893/200000000 : ℝ)|^2177 ≤ (94187293561/50000000000000 : ℝ)^1665
        have hw : |(-1647893/200000000 : ℝ)|=(1647893/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5713296001/10000000000 : ℝ)|^2177 ≤ (24049030447303/50000000000000 : ℝ)^1665
        have hw : |(5713296001/10000000000 : ℝ)|=(5713296001/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1509734957/2500000000 : ℝ)|^2177 ≤ (51713564511337/100000000000000 : ℝ)^1665
        have hw : |(1509734957/2500000000 : ℝ)|=(1509734957/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1394_s3_9 (p : ℝ) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ)) (x : Fin 3 → ℝ) :
    (103455571/1000000000 : ℝ)*x 0 + (-168286289/400000000 : ℝ)*x 1 + (1747529867/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (103455571/1000000000 : ℝ)^2177 ≤ (5149716297521/100000000000000 : ℝ)^1665 := by
    have hnat : (103455571 : ℕ)^2177*100000000000000^1665 ≤ 5149716297521^1665*1000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      103455571 1000000000 5149716297521 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (168286289/400000000 : ℝ)^2177 ≤ (6447516367119/20000000000000 : ℝ)^1665 := by
    have hnat : (168286289 : ℕ)^2177*20000000000000^1665 ≤ 6447516367119^1665*400000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      168286289 400000000 6447516367119 20000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1747529867/2500000000 : ℝ)^2177 ≤ (62612701851163/100000000000000 : ℝ)^1665 := by
    have hnat : (1747529867 : ℕ)^2177*100000000000000^1665 ≤ 62612701851163^1665*2500000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1747529867 2500000000 62612701851163 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2177/512 : ℝ)) 2177 1665 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(103455571/1000000000 : ℝ), (-168286289/400000000 : ℝ), (1747529867/2500000000 : ℝ)] ![(5149716297521/100000000000000 : ℝ), (6447516367119/20000000000000 : ℝ), (62612701851163/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(103455571/1000000000 : ℝ)|^2177 ≤ (5149716297521/100000000000000 : ℝ)^1665
        have hw : |(103455571/1000000000 : ℝ)|=(103455571/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-168286289/400000000 : ℝ)|^2177 ≤ (6447516367119/20000000000000 : ℝ)^1665
        have hw : |(-168286289/400000000 : ℝ)|=(168286289/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1747529867/2500000000 : ℝ)|^2177 ≤ (62612701851163/100000000000000 : ℝ)^1665
        have hw : |(1747529867/2500000000 : ℝ)|=(1747529867/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1394_s3_10 (p : ℝ) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ)) (x : Fin 3 → ℝ) :
    (258643409/2500000000 : ℝ)*x 0 + (3495079961/5000000000 : ℝ)*x 1 + (-4207098291/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (258643409/2500000000 : ℝ)^2177 ≤ (5149832967243/100000000000000 : ℝ)^1665 := by
    have hnat : (258643409 : ℕ)^2177*100000000000000^1665 ≤ 5149832967243^1665*2500000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      258643409 2500000000 5149832967243 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3495079961/5000000000 : ℝ)^2177 ≤ (31306587819493/50000000000000 : ℝ)^1665 := by
    have hnat : (3495079961 : ℕ)^2177*50000000000000^1665 ≤ 31306587819493^1665*5000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3495079961 5000000000 31306587819493 50000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4207098291/10000000000 : ℝ)^2177 ≤ (32236991385917/100000000000000 : ℝ)^1665 := by
    have hnat : (4207098291 : ℕ)^2177*100000000000000^1665 ≤ 32236991385917^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4207098291 10000000000 32236991385917 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2177/512 : ℝ)) 2177 1665 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(258643409/2500000000 : ℝ), (3495079961/5000000000 : ℝ), (-4207098291/10000000000 : ℝ)] ![(5149832967243/100000000000000 : ℝ), (31306587819493/50000000000000 : ℝ), (32236991385917/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(258643409/2500000000 : ℝ)|^2177 ≤ (5149832967243/100000000000000 : ℝ)^1665
        have hw : |(258643409/2500000000 : ℝ)|=(258643409/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3495079961/5000000000 : ℝ)|^2177 ≤ (31306587819493/50000000000000 : ℝ)^1665
        have hw : |(3495079961/5000000000 : ℝ)|=(3495079961/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-4207098291/10000000000 : ℝ)|^2177 ≤ (32236991385917/100000000000000 : ℝ)^1665
        have hw : |(-4207098291/10000000000 : ℝ)|=(4207098291/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1394_s3_11 (p : ℝ) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ)) (x : Fin 3 → ℝ) :
    (487779861/5000000000 : ℝ)*x 0 + (5825832401/10000000000 : ℝ)*x 1 + (5511622933/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (487779861/5000000000 : ℝ)^2177 ≤ (4769159370191/100000000000000 : ℝ)^1665 := by
    have hnat : (487779861 : ℕ)^2177*100000000000000^1665 ≤ 4769159370191^1665*5000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      487779861 5000000000 4769159370191 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5825832401/10000000000 : ℝ)^2177 ≤ (1541891547043/3125000000000 : ℝ)^1665 := by
    have hnat : (5825832401 : ℕ)^2177*3125000000000^1665 ≤ 1541891547043^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5825832401 10000000000 1541891547043 3125000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5511622933/10000000000 : ℝ)^2177 ≤ (22945155553481/50000000000000 : ℝ)^1665 := by
    have hnat : (5511622933 : ℕ)^2177*50000000000000^1665 ≤ 22945155553481^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5511622933 10000000000 22945155553481 50000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2177/512 : ℝ)) 2177 1665 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(487779861/5000000000 : ℝ), (5825832401/10000000000 : ℝ), (5511622933/10000000000 : ℝ)] ![(4769159370191/100000000000000 : ℝ), (1541891547043/3125000000000 : ℝ), (22945155553481/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(487779861/5000000000 : ℝ)|^2177 ≤ (4769159370191/100000000000000 : ℝ)^1665
        have hw : |(487779861/5000000000 : ℝ)|=(487779861/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5825832401/10000000000 : ℝ)|^2177 ≤ (1541891547043/3125000000000 : ℝ)^1665
        have hw : |(5825832401/10000000000 : ℝ)|=(5825832401/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5511622933/10000000000 : ℝ)|^2177 ≤ (22945155553481/50000000000000 : ℝ)^1665
        have hw : |(5511622933/10000000000 : ℝ)|=(5511622933/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1394_s3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (156781207/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (15913/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2543/25000 : ℝ)*pair X i i ≤ pair X i h) :
    (221/2000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (14967/100000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (15913/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (2543/25000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (15913/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (2543/25000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (15913/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (2543/25000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (15913/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (2543/25000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (15913/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (2543/25000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (15913/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (2543/25000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (2543/25000 : ℝ) ^ (4353/1024 : ℝ) ≤ (301632176931199/5000000000000000000 : ℝ) := by
    have hpowers : (2543/25000 : ℝ)^4353 ≤ (301632176931199/5000000000000000000 : ℝ)^1024 := by
      have hnat : (2543 : ℕ)^4353*5000000000000000000^1024 ≤ 301632176931199^1024*25000^4353 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2543 25000 301632176931199 5000000000000000000 4353 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2543/25000 : ℝ)) (X := (301632176931199/5000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4353 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (15913/100000 : ℝ) ^ (4353/1024 : ℝ) ≤ (2526659651716217/6250000000000000000 : ℝ) := by
    have hpowers : (15913/100000 : ℝ)^4353 ≤ (2526659651716217/6250000000000000000 : ℝ)^1024 := by
      have hnat : (15913 : ℕ)^4353*6250000000000000000^1024 ≤ 2526659651716217^1024*100000^4353 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        15913 100000 2526659651716217 6250000000000000000 4353 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (15913/100000 : ℝ)) (X := (2526659651716217/6250000000000000000 : ℝ)) (by norm_num) (by norm_num) 4353 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (2500301632176931199/2500000000000000000 : ℝ) ≤ (10000283810797459/10000000000000000 : ℝ) ^ (4353/1024 : ℝ) := by
    have hpowers : (2500301632176931199/2500000000000000000 : ℝ)^1024 ≤ (10000283810797459/10000000000000000 : ℝ)^4353 := by
      have hnat : (2500301632176931199 : ℕ)^1024*10000000000000000^4353 ≤ 10000283810797459^4353*2500000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2500301632176931199 2500000000000000000 10000283810797459 10000000000000000 1024 4353 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000283810797459/10000000000000000 : ℝ)) (X := (2500301632176931199/2500000000000000000 : ℝ)) (by norm_num) 4353 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (25011614799491520863/25000000000000000000 : ℝ) ≤ (10001092712369279/10000000000000000 : ℝ) ^ (4353/1024 : ℝ) := by
    have hpowers : (25011614799491520863/25000000000000000000 : ℝ)^1024 ≤ (10001092712369279/10000000000000000 : ℝ)^4353 := by
      have hnat : (25011614799491520863 : ℕ)^1024*10000000000000000^4353 ≤ 10001092712369279^4353*25000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25011614799491520863 25000000000000000000 10001092712369279 10000000000000000 1024 4353 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001092712369279/10000000000000000 : ℝ)) (X := (25011614799491520863/25000000000000000000 : ℝ)) (by norm_num) 4353 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (3127526659651716217/3125000000000000000 : ℝ) ≤ (10001901613941099/10000000000000000 : ℝ) ^ (4353/1024 : ℝ) := by
    have hpowers : (3127526659651716217/3125000000000000000 : ℝ)^1024 ≤ (10001901613941099/10000000000000000 : ℝ)^4353 := by
      have hnat : (3127526659651716217 : ℕ)^1024*10000000000000000^4353 ≤ 10001901613941099^4353*3125000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3127526659651716217 3125000000000000000 10001901613941099 10000000000000000 1024 4353 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001901613941099/10000000000000000 : ℝ)) (X := (3127526659651716217/3125000000000000000 : ℝ)) (by norm_num) 4353 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(301632176931199/5000000000000000000 : ℝ) ≤ ((57395173064211106039/57410000000000000000 : ℝ)+2*(40445078591/28705000000000 : ℝ)*(2543/25000 : ℝ))^(4353/1024 : ℝ) := by
    rw [show (57395173064211106039/57410000000000000000 : ℝ)+2*(40445078591/28705000000000 : ℝ)*(2543/25000 : ℝ)=(10000283810797459/10000000000000000 : ℝ) by norm_num, show 1+2*(301632176931199/5000000000000000000 : ℝ)=(2500301632176931199/2500000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(2526659651716217/6250000000000000000 : ℝ)+(301632176931199/5000000000000000000 : ℝ) ≤ ((57395173064211106039/57410000000000000000 : ℝ)+(40445078591/28705000000000 : ℝ)*((15913/100000 : ℝ)+(2543/25000 : ℝ)))^(4353/1024 : ℝ) := by
    rw [show (57395173064211106039/57410000000000000000 : ℝ)+(40445078591/28705000000000 : ℝ)*((15913/100000 : ℝ)+(2543/25000 : ℝ))=(10001092712369279/10000000000000000 : ℝ) by norm_num, show 1+(2526659651716217/6250000000000000000 : ℝ)+(301632176931199/5000000000000000000 : ℝ)=(25011614799491520863/25000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(2526659651716217/6250000000000000000 : ℝ) ≤ ((57395173064211106039/57410000000000000000 : ℝ)+2*(40445078591/28705000000000 : ℝ)*(15913/100000 : ℝ))^(4353/1024 : ℝ) := by
    rw [show (57395173064211106039/57410000000000000000 : ℝ)+2*(40445078591/28705000000000 : ℝ)*(15913/100000 : ℝ)=(10001901613941099/10000000000000000 : ℝ) by norm_num, show 1+2*(2526659651716217/6250000000000000000 : ℝ)=(3127526659651716217/3125000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (57395173064211106039/57410000000000000000 : ℝ)*(X 1 0+X 2 0)+(40445078591/28705000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4353/1024 : ℝ)) (lo := (2543/25000 : ℝ)) (hi := (15913/100000 : ℝ)) (c := (57395173064211106039/57410000000000000000 : ℝ)) (alpha := (40445078591/28705000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (57395173064211106039/57410000000000000000 : ℝ)*(X 0 1+X 2 1)+(40445078591/28705000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4353/1024 : ℝ)) (lo := (2543/25000 : ℝ)) (hi := (15913/100000 : ℝ)) (c := (57395173064211106039/57410000000000000000 : ℝ)) (alpha := (40445078591/28705000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (57395173064211106039/57410000000000000000 : ℝ)*(X 0 2+X 1 2)+(40445078591/28705000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4353/1024 : ℝ)) (lo := (2543/25000 : ℝ)) (hi := (15913/100000 : ℝ)) (c := (57395173064211106039/57410000000000000000 : ℝ)) (alpha := (40445078591/28705000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-499647173/2500000000 : ℝ)*X 0 0+(2710492301/5000000000 : ℝ)*X 0 1+(5235962147/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1394_s3_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((2675427893/5000000000 : ℝ)*X 1 0+(-2093034243/10000000000 : ℝ)*X 1 1+(5235961653/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1394_s3_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((2675427499/5000000000 : ℝ)*X 2 0+(1047192503/2000000000 : ℝ)*X 2 1+(-2093034153/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1394_s3_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((86248253/200000000 : ℝ)*X 0 0+(4118976411/10000000000 : ℝ)*X 0 1+(225705713/500000000 : ℝ)*X 0 2+(86248253/200000000 : ℝ)*X 1 0+(4118976411/10000000000 : ℝ)*X 1 1+(225705713/500000000 : ℝ)*X 1 2+(86248253/200000000 : ℝ)*X 2 0+(4118976411/10000000000 : ℝ)*X 2 1+(225705713/500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1394_s3_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-999302559/5000000000 : ℝ)*X 0 0+(5236712499/10000000000 : ℝ)*X 0 1+(2710115051/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1394_s3_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((2651462401/5000000000 : ℝ)*X 1 0+(-954382819/5000000000 : ℝ)*X 1 1+(2710115307/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1394_s3_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((1060585179/2000000000 : ℝ)*X 2 0+(5420229759/10000000000 : ℝ)*X 2 1+(-954382661/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1394_s3_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((1078112593/2500000000 : ℝ)*X 0 0+(4512511679/10000000000 : ℝ)*X 0 1+(4120586333/10000000000 : ℝ)*X 0 2+(1078112593/2500000000 : ℝ)*X 1 0+(4512511679/10000000000 : ℝ)*X 1 1+(4120586333/10000000000 : ℝ)*X 1 2+(1078112593/2500000000 : ℝ)*X 2 0+(4512511679/10000000000 : ℝ)*X 2 1+(4120586333/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1394_s3_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp8 : ((-1647893/200000000 : ℝ)*X 0 0+(5713296001/10000000000 : ℝ)*X 0 1+(1509734957/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1394_s3_8 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp9 : ((103455571/1000000000 : ℝ)*X 1 0+(-168286289/400000000 : ℝ)*X 1 1+(1747529867/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1394_s3_9 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp10 : ((258643409/2500000000 : ℝ)*X 2 0+(3495079961/5000000000 : ℝ)*X 2 1+(-4207098291/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1394_s3_10 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp11 : ((487779861/5000000000 : ℝ)*X 0 0+(5825832401/10000000000 : ℝ)*X 0 1+(5511622933/10000000000 : ℝ)*X 0 2+(487779861/5000000000 : ℝ)*X 1 0+(5825832401/10000000000 : ℝ)*X 1 1+(5511622933/10000000000 : ℝ)*X 1 2+(487779861/5000000000 : ℝ)*X 2 0+(5825832401/10000000000 : ℝ)*X 2 1+(5511622933/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1394_s3_11 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (1772202563223536874207/114820000000000000000000000 : ℝ) := by norm_num
    linear_combination (393247819/100000000000000 : ℝ)*(lower2) + (495969861439261/12500000000000 : ℝ)*(major0) + (495969861439261/12500000000000 : ℝ)*(major1) + (495969861439261/12500000000000 : ℝ)*(major2) + (5404750475587599/100000000000000 : ℝ)*(sp0) + (2702366898932693/50000000000000 : ℝ)*(sp1) + (168898507161141/3125000000000 : ℝ)*(sp2) + (632690188717683/25000000000000 : ℝ)*(sp3) + (19961623591/100000000000000 : ℝ)*(sp5) + (3242459353/100000000000000 : ℝ)*(sp6) + (378612061/50000000000000 : ℝ)*(sp7) + (2498014133/50000000000000 : ℝ)*(sp8) + (1712126887/100000000000000 : ℝ)*(sp9) + (284830263/100000000000000 : ℝ)*(sp11) + (2530761796925117/100000000000000 : ℝ)*(f.failure) + (1080951094323173/20000000000000 : ℝ)*(f.sum) + (2272712841251/574100000000000000000000000 : ℝ)*base66 + (876463050718827821/717625000000000000000000000000000 : ℝ)*base68 + (3707232003872547179/717625000000000000000000000000000 : ℝ)*base69 + (5840641718538547179/717625000000000000000000000000000 : ℝ)*base71 + (908131715197/574100000000000000000000000 : ℝ)*base74 + (4688942467806672179/717625000000000000000000000000000 : ℝ)*base75 + (509112940259327821/717625000000000000000000000000000 : ℝ)*base78 + (1075043338664202821/717625000000000000000000000000000 : ℝ)*base80 + (2133809012689/5741000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base86 + (68123781/10000000000000000000000 : ℝ)*base90 + (68123781/10000000000000000000000 : ℝ)*base92 + (68123781/10000000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (347118108257976108646120119/287050000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (30243961/100000000000000 : ℝ)*(lower4) + (400029107535093/10000000000000 : ℝ)*(major0) + (400029107535093/10000000000000 : ℝ)*(major1) + (400029107535093/10000000000000 : ℝ)*(major2) + (2142605529/20000000000000 : ℝ)*(sp1) + (1858913041/100000000000000 : ℝ)*(sp3) + (2724534218459013/50000000000000 : ℝ)*(sp4) + (5449059348331573/100000000000000 : ℝ)*(sp5) + (170283397357987/3125000000000 : ℝ)*(sp6) + (510301743625567/20000000000000 : ℝ)*(sp7) + (14586919/800000000000 : ℝ)*(sp8) + (49730921/25000000000000 : ℝ)*(sp9) + (772413659/50000000000000 : ℝ)*(sp10) + (254613881/20000000000000 : ℝ)*(sp11) + (2551511850110281/100000000000000 : ℝ)*(f.failure) + (2724535130141451/50000000000000 : ℝ)*(f.sum) + (3252933563889/2870500000000000000000000000 : ℝ)*base65 + (285872090124273373/574100000000000000000000000000000 : ℝ)*base68 + (1033039609421526627/574100000000000000000000000000000 : ℝ)*base69 + (8738729754584873373/574100000000000000000000000000000 : ℝ)*base72 + (1827600342343/1435250000000000000000000000 : ℝ)*base74 + (2482301687066826627/574100000000000000000000000000000 : ℝ)*base75 + (2888332242009926627/574100000000000000000000000000000 : ℝ)*base77 + (2102440399593426627/574100000000000000000000000000000 : ℝ)*base79 + (587893412017/2870500000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base84 + (61710833/10000000000000000000000 : ℝ)*base90 + (61710833/10000000000000000000000 : ℝ)*base92 + (61710833/10000000000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1394_s3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (156781207/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (15913/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2543/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (221/2000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14967/100000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1394_s3 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1394_s4_0 (p : ℝ) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-1999685623/10000000000 : ℝ)*x 0 + (5411791427/10000000000 : ℝ)*x 1 + (5244433671/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1999685623/10000000000 : ℝ)^2177 ≤ (12189957918017/100000000000000 : ℝ)^1665 := by
    have hnat : (1999685623 : ℕ)^2177*100000000000000^1665 ≤ 12189957918017^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1999685623 10000000000 12189957918017 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5411791427/10000000000 : ℝ)^2177 ≤ (8961308263227/20000000000000 : ℝ)^1665 := by
    have hnat : (5411791427 : ℕ)^2177*20000000000000^1665 ≤ 8961308263227^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5411791427 10000000000 8961308263227 20000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5244433671/10000000000 : ℝ)^2177 ≤ (43003500749971/100000000000000 : ℝ)^1665 := by
    have hnat : (5244433671 : ℕ)^2177*100000000000000^1665 ≤ 43003500749971^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5244433671 10000000000 43003500749971 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2177/512 : ℝ)) 2177 1665 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1999685623/10000000000 : ℝ), (5411791427/10000000000 : ℝ), (5244433671/10000000000 : ℝ)] ![(12189957918017/100000000000000 : ℝ), (8961308263227/20000000000000 : ℝ), (43003500749971/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1999685623/10000000000 : ℝ)|^2177 ≤ (12189957918017/100000000000000 : ℝ)^1665
        have hw : |(-1999685623/10000000000 : ℝ)|=(1999685623/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5411791427/10000000000 : ℝ)|^2177 ≤ (8961308263227/20000000000000 : ℝ)^1665
        have hw : |(5411791427/10000000000 : ℝ)|=(5411791427/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5244433671/10000000000 : ℝ)|^2177 ≤ (43003500749971/100000000000000 : ℝ)^1665
        have hw : |(5244433671/10000000000 : ℝ)|=(5244433671/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1394_s4_1 (p : ℝ) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ)) (x : Fin 3 → ℝ) :
    (41785103/78125000 : ℝ)*x 0 + (-1042473931/5000000000 : ℝ)*x 1 + (5244433743/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (41785103/78125000 : ℝ)^2177 ≤ (8824509437393/20000000000000 : ℝ)^1665 := by
    have hnat : (41785103 : ℕ)^2177*20000000000000^1665 ≤ 8824509437393^1665*78125000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      41785103 78125000 8824509437393 20000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1042473931/5000000000 : ℝ)^2177 ≤ (2574790254059/20000000000000 : ℝ)^1665 := by
    have hnat : (1042473931 : ℕ)^2177*20000000000000^1665 ≤ 2574790254059^1665*5000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1042473931 5000000000 2574790254059 20000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5244433743/10000000000 : ℝ)^2177 ≤ (10750875380477/25000000000000 : ℝ)^1665 := by
    have hnat : (5244433743 : ℕ)^2177*25000000000000^1665 ≤ 10750875380477^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5244433743 10000000000 10750875380477 25000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2177/512 : ℝ)) 2177 1665 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(41785103/78125000 : ℝ), (-1042473931/5000000000 : ℝ), (5244433743/10000000000 : ℝ)] ![(8824509437393/20000000000000 : ℝ), (2574790254059/20000000000000 : ℝ), (10750875380477/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(41785103/78125000 : ℝ)|^2177 ≤ (8824509437393/20000000000000 : ℝ)^1665
        have hw : |(41785103/78125000 : ℝ)|=(41785103/78125000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1042473931/5000000000 : ℝ)|^2177 ≤ (2574790254059/20000000000000 : ℝ)^1665
        have hw : |(-1042473931/5000000000 : ℝ)|=(1042473931/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5244433743/10000000000 : ℝ)|^2177 ≤ (10750875380477/25000000000000 : ℝ)^1665
        have hw : |(5244433743/10000000000 : ℝ)|=(5244433743/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1394_s4_2 (p : ℝ) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ)) (x : Fin 3 → ℝ) :
    (5348493539/10000000000 : ℝ)*x 0 + (5244433691/10000000000 : ℝ)*x 1 + (-2084947457/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5348493539/10000000000 : ℝ)^2177 ≤ (44122551016109/100000000000000 : ℝ)^1665 := by
    have hnat : (5348493539 : ℕ)^2177*100000000000000^1665 ≤ 44122551016109^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5348493539 10000000000 44122551016109 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5244433691/10000000000 : ℝ)^2177 ≤ (21501750482199/50000000000000 : ℝ)^1665 := by
    have hnat : (5244433691 : ℕ)^2177*50000000000000^1665 ≤ 21501750482199^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5244433691 10000000000 21501750482199 50000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2084947457/10000000000 : ℝ)^2177 ≤ (2574789600107/20000000000000 : ℝ)^1665 := by
    have hnat : (2084947457 : ℕ)^2177*20000000000000^1665 ≤ 2574789600107^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2084947457 10000000000 2574789600107 20000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2177/512 : ℝ)) 2177 1665 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5348493539/10000000000 : ℝ), (5244433691/10000000000 : ℝ), (-2084947457/10000000000 : ℝ)] ![(44122551016109/100000000000000 : ℝ), (21501750482199/50000000000000 : ℝ), (2574789600107/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5348493539/10000000000 : ℝ)|^2177 ≤ (44122551016109/100000000000000 : ℝ)^1665
        have hw : |(5348493539/10000000000 : ℝ)|=(5348493539/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5244433691/10000000000 : ℝ)|^2177 ≤ (21501750482199/50000000000000 : ℝ)^1665
        have hw : |(5244433691/10000000000 : ℝ)|=(5244433691/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2084947457/10000000000 : ℝ)|^2177 ≤ (2574789600107/20000000000000 : ℝ)^1665
        have hw : |(-2084947457/10000000000 : ℝ)|=(2084947457/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1394_s4_3 (p : ℝ) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ)) (x : Fin 3 → ℝ) :
    (67391919/156250000 : ℝ)*x 0 + (4137756561/10000000000 : ℝ)*x 1 + (2247584949/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (67391919/156250000 : ℝ)^2177 ≤ (8325729786121/25000000000000 : ℝ)^1665 := by
    have hnat : (67391919 : ℕ)^2177*25000000000000^1665 ≤ 8325729786121^1665*156250000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      67391919 156250000 8325729786121 25000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4137756561/10000000000 : ℝ)^2177 ≤ (15772018615629/50000000000000 : ℝ)^1665 := by
    have hnat : (4137756561 : ℕ)^2177*50000000000000^1665 ≤ 15772018615629^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4137756561 10000000000 15772018615629 50000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2247584949/5000000000 : ℝ)^2177 ≤ (35153043607567/100000000000000 : ℝ)^1665 := by
    have hnat : (2247584949 : ℕ)^2177*100000000000000^1665 ≤ 35153043607567^1665*5000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2247584949 5000000000 35153043607567 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2177/512 : ℝ)) 2177 1665 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(67391919/156250000 : ℝ), (4137756561/10000000000 : ℝ), (2247584949/5000000000 : ℝ)] ![(8325729786121/25000000000000 : ℝ), (15772018615629/50000000000000 : ℝ), (35153043607567/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(67391919/156250000 : ℝ)|^2177 ≤ (8325729786121/25000000000000 : ℝ)^1665
        have hw : |(67391919/156250000 : ℝ)|=(67391919/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4137756561/10000000000 : ℝ)|^2177 ≤ (15772018615629/50000000000000 : ℝ)^1665
        have hw : |(4137756561/10000000000 : ℝ)|=(4137756561/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2247584949/5000000000 : ℝ)|^2177 ≤ (35153043607567/100000000000000 : ℝ)^1665
        have hw : |(2247584949/5000000000 : ℝ)|=(2247584949/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1394_s4_4 (p : ℝ) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-1999697847/10000000000 : ℝ)*x 0 + (2622523897/5000000000 : ℝ)*x 1 + (2705587093/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1999697847/10000000000 : ℝ)^2177 ≤ (121900553493/1000000000000 : ℝ)^1665 := by
    have hnat : (1999697847 : ℕ)^2177*1000000000000^1665 ≤ 121900553493^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1999697847 10000000000 121900553493 1000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2622523897/5000000000 : ℝ)^2177 ≤ (43010085095103/100000000000000 : ℝ)^1665 := by
    have hnat : (2622523897 : ℕ)^2177*100000000000000^1665 ≤ 43010085095103^1665*5000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2622523897 5000000000 43010085095103 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2705587093/5000000000 : ℝ)^2177 ≤ (11199964885803/25000000000000 : ℝ)^1665 := by
    have hnat : (2705587093 : ℕ)^2177*25000000000000^1665 ≤ 11199964885803^1665*5000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2705587093 5000000000 11199964885803 25000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2177/512 : ℝ)) 2177 1665 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1999697847/10000000000 : ℝ), (2622523897/5000000000 : ℝ), (2705587093/5000000000 : ℝ)] ![(121900553493/1000000000000 : ℝ), (43010085095103/100000000000000 : ℝ), (11199964885803/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1999697847/10000000000 : ℝ)|^2177 ≤ (121900553493/1000000000000 : ℝ)^1665
        have hw : |(-1999697847/10000000000 : ℝ)|=(1999697847/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2622523897/5000000000 : ℝ)|^2177 ≤ (43010085095103/100000000000000 : ℝ)^1665
        have hw : |(2622523897/5000000000 : ℝ)|=(2622523897/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2705587093/5000000000 : ℝ)|^2177 ≤ (11199964885803/25000000000000 : ℝ)^1665
        have hw : |(2705587093/5000000000 : ℝ)|=(2705587093/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1394_s4_5 (p : ℝ) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ)) (x : Fin 3 → ℝ) :
    (331571183/625000000 : ℝ)*x 0 + (-1918206947/10000000000 : ℝ)*x 1 + (1352793577/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (331571183/625000000 : ℝ)^2177 ≤ (2182774909813/5000000000000 : ℝ)^1665 := by
    have hnat : (331571183 : ℕ)^2177*5000000000000^1665 ≤ 2182774909813^1665*625000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      331571183 625000000 2182774909813 5000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1918206947/10000000000 : ℝ)^2177 ≤ (5772320463939/50000000000000 : ℝ)^1665 := by
    have hnat : (1918206947 : ℕ)^2177*50000000000000^1665 ≤ 5772320463939^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1918206947 10000000000 5772320463939 50000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1352793577/2500000000 : ℝ)^2177 ≤ (44799860863867/100000000000000 : ℝ)^1665 := by
    have hnat : (1352793577 : ℕ)^2177*100000000000000^1665 ≤ 44799860863867^1665*2500000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1352793577 2500000000 44799860863867 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2177/512 : ℝ)) 2177 1665 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(331571183/625000000 : ℝ), (-1918206947/10000000000 : ℝ), (1352793577/2500000000 : ℝ)] ![(2182774909813/5000000000000 : ℝ), (5772320463939/50000000000000 : ℝ), (44799860863867/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(331571183/625000000 : ℝ)|^2177 ≤ (2182774909813/5000000000000 : ℝ)^1665
        have hw : |(331571183/625000000 : ℝ)|=(331571183/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1918206947/10000000000 : ℝ)|^2177 ≤ (5772320463939/50000000000000 : ℝ)^1665
        have hw : |(-1918206947/10000000000 : ℝ)|=(1918206947/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1352793577/2500000000 : ℝ)|^2177 ≤ (44799860863867/100000000000000 : ℝ)^1665
        have hw : |(1352793577/2500000000 : ℝ)|=(1352793577/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1394_s4_6 (p : ℝ) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ)) (x : Fin 3 → ℝ) :
    (5305138873/10000000000 : ℝ)*x 0 + (5411174263/10000000000 : ℝ)*x 1 + (-479551771/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5305138873/10000000000 : ℝ)^2177 ≤ (2728468600281/6250000000000 : ℝ)^1665 := by
    have hnat : (5305138873 : ℕ)^2177*6250000000000^1665 ≤ 2728468600281^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5305138873 10000000000 2728468600281 6250000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5411174263/10000000000 : ℝ)^2177 ≤ (2239993018837/5000000000000 : ℝ)^1665 := by
    have hnat : (5411174263 : ℕ)^2177*5000000000000^1665 ≤ 2239993018837^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5411174263 10000000000 2239993018837 5000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (479551771/2500000000 : ℝ)^2177 ≤ (2308928401191/20000000000000 : ℝ)^1665 := by
    have hnat : (479551771 : ℕ)^2177*20000000000000^1665 ≤ 2308928401191^1665*2500000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      479551771 2500000000 2308928401191 20000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2177/512 : ℝ)) 2177 1665 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5305138873/10000000000 : ℝ), (5411174263/10000000000 : ℝ), (-479551771/2500000000 : ℝ)] ![(2728468600281/6250000000000 : ℝ), (2239993018837/5000000000000 : ℝ), (2308928401191/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5305138873/10000000000 : ℝ)|^2177 ≤ (2728468600281/6250000000000 : ℝ)^1665
        have hw : |(5305138873/10000000000 : ℝ)|=(5305138873/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5411174263/10000000000 : ℝ)|^2177 ≤ (2239993018837/5000000000000 : ℝ)^1665
        have hw : |(5411174263/10000000000 : ℝ)|=(5411174263/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-479551771/2500000000 : ℝ)|^2177 ≤ (2308928401191/20000000000000 : ℝ)^1665
        have hw : |(-479551771/2500000000 : ℝ)|=(479551771/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1394_s4_7 (p : ℝ) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ)) (x : Fin 3 → ℝ) :
    (4313108821/10000000000 : ℝ)*x 0 + (449385857/1000000000 : ℝ)*x 1 + (2069537631/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4313108821/10000000000 : ℝ)^2177 ≤ (33303181684773/100000000000000 : ℝ)^1665 := by
    have hnat : (4313108821 : ℕ)^2177*100000000000000^1665 ≤ 33303181684773^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4313108821 10000000000 33303181684773 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (449385857/1000000000 : ℝ)^2177 ≤ (35139635951323/100000000000000 : ℝ)^1665 := by
    have hnat : (449385857 : ℕ)^2177*100000000000000^1665 ≤ 35139635951323^1665*1000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      449385857 1000000000 35139635951323 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2069537631/5000000000 : ℝ)^2177 ≤ (6311436467777/20000000000000 : ℝ)^1665 := by
    have hnat : (2069537631 : ℕ)^2177*20000000000000^1665 ≤ 6311436467777^1665*5000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2069537631 5000000000 6311436467777 20000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2177/512 : ℝ)) 2177 1665 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4313108821/10000000000 : ℝ), (449385857/1000000000 : ℝ), (2069537631/5000000000 : ℝ)] ![(33303181684773/100000000000000 : ℝ), (35139635951323/100000000000000 : ℝ), (6311436467777/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4313108821/10000000000 : ℝ)|^2177 ≤ (33303181684773/100000000000000 : ℝ)^1665
        have hw : |(4313108821/10000000000 : ℝ)|=(4313108821/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(449385857/1000000000 : ℝ)|^2177 ≤ (35139635951323/100000000000000 : ℝ)^1665
        have hw : |(449385857/1000000000 : ℝ)|=(449385857/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2069537631/5000000000 : ℝ)|^2177 ≤ (6311436467777/20000000000000 : ℝ)^1665
        have hw : |(2069537631/5000000000 : ℝ)|=(2069537631/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1394_s4 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (156781207/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14967/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (221/2000 : ℝ)*pair X i i ≤ pair X i h) :
    (11231/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (591/4000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (14967/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (221/2000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (14967/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (221/2000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (14967/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (221/2000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (14967/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (221/2000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (14967/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (221/2000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (14967/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (221/2000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (221/2000 : ℝ) ^ (4353/1024 : ℝ) ≤ (1072174510067603/12500000000000000000 : ℝ) := by
    have hpowers : (221/2000 : ℝ)^4353 ≤ (1072174510067603/12500000000000000000 : ℝ)^1024 := by
      have hnat : (221 : ℕ)^4353*12500000000000000000^1024 ≤ 1072174510067603^1024*2000^4353 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        221 2000 1072174510067603 12500000000000000000 4353 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (221/2000 : ℝ)) (X := (1072174510067603/12500000000000000000 : ℝ)) (by norm_num) (by norm_num) 4353 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (14967/100000 : ℝ) ^ (4353/1024 : ℝ) ≤ (15577121098432143/50000000000000000000 : ℝ) := by
    have hpowers : (14967/100000 : ℝ)^4353 ≤ (15577121098432143/50000000000000000000 : ℝ)^1024 := by
      have hnat : (14967 : ℕ)^4353*50000000000000000000^1024 ≤ 15577121098432143^1024*100000^4353 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        14967 100000 15577121098432143 50000000000000000000 4353 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (14967/100000 : ℝ)) (X := (15577121098432143/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4353 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (6251072174510067603/6250000000000000000 : ℝ) ≤ (2500100880743097/2500000000000000 : ℝ) ^ (4353/1024 : ℝ) := by
    have hpowers : (6251072174510067603/6250000000000000000 : ℝ)^1024 ≤ (2500100880743097/2500000000000000 : ℝ)^4353 := by
      have hnat : (6251072174510067603 : ℕ)^1024*2500000000000000^4353 ≤ 2500100880743097^4353*6250000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        6251072174510067603 6250000000000000000 2500100880743097 2500000000000000 1024 4353 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2500100880743097/2500000000000000 : ℝ)) (X := (6251072174510067603/6250000000000000000 : ℝ)) (by norm_num) 4353 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (10003973163827740511/10000000000000000000 : ℝ) ≤ (250023362633763/250000000000000 : ℝ) ^ (4353/1024 : ℝ) := by
    have hpowers : (10003973163827740511/10000000000000000000 : ℝ)^1024 ≤ (250023362633763/250000000000000 : ℝ)^4353 := by
      have hnat : (10003973163827740511 : ℕ)^1024*250000000000000^4353 ≤ 250023362633763^4353*10000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10003973163827740511 10000000000000000000 250023362633763 250000000000000 1024 4353 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (250023362633763/250000000000000 : ℝ)) (X := (10003973163827740511/10000000000000000000 : ℝ)) (by norm_num) 4353 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (25015577121098432143/25000000000000000000 : ℝ) ≤ (2500366371932163/2500000000000000 : ℝ) ^ (4353/1024 : ℝ) := by
    have hpowers : (25015577121098432143/25000000000000000000 : ℝ)^1024 ≤ (2500366371932163/2500000000000000 : ℝ)^4353 := by
      have hnat : (25015577121098432143 : ℕ)^1024*2500000000000000^4353 ≤ 2500366371932163^4353*25000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25015577121098432143 25000000000000000000 2500366371932163 2500000000000000 1024 4353 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2500366371932163/2500000000000000 : ℝ)) (X := (25015577121098432143/25000000000000000000 : ℝ)) (by norm_num) 4353 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(1072174510067603/12500000000000000000 : ℝ) ≤ ((9789961472231531649/9792500000000000000 : ℝ)+2*(132745594533/97925000000000 : ℝ)*(221/2000 : ℝ))^(4353/1024 : ℝ) := by
    rw [show (9789961472231531649/9792500000000000000 : ℝ)+2*(132745594533/97925000000000 : ℝ)*(221/2000 : ℝ)=(2500100880743097/2500000000000000 : ℝ) by norm_num, show 1+2*(1072174510067603/12500000000000000000 : ℝ)=(6251072174510067603/6250000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(15577121098432143/50000000000000000000 : ℝ)+(1072174510067603/12500000000000000000 : ℝ) ≤ ((9789961472231531649/9792500000000000000 : ℝ)+(132745594533/97925000000000 : ℝ)*((14967/100000 : ℝ)+(221/2000 : ℝ)))^(4353/1024 : ℝ) := by
    rw [show (9789961472231531649/9792500000000000000 : ℝ)+(132745594533/97925000000000 : ℝ)*((14967/100000 : ℝ)+(221/2000 : ℝ))=(250023362633763/250000000000000 : ℝ) by norm_num, show 1+(15577121098432143/50000000000000000000 : ℝ)+(1072174510067603/12500000000000000000 : ℝ)=(10003973163827740511/10000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(15577121098432143/50000000000000000000 : ℝ) ≤ ((9789961472231531649/9792500000000000000 : ℝ)+2*(132745594533/97925000000000 : ℝ)*(14967/100000 : ℝ))^(4353/1024 : ℝ) := by
    rw [show (9789961472231531649/9792500000000000000 : ℝ)+2*(132745594533/97925000000000 : ℝ)*(14967/100000 : ℝ)=(2500366371932163/2500000000000000 : ℝ) by norm_num, show 1+2*(15577121098432143/50000000000000000000 : ℝ)=(25015577121098432143/25000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (9789961472231531649/9792500000000000000 : ℝ)*(X 1 0+X 2 0)+(132745594533/97925000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4353/1024 : ℝ)) (lo := (221/2000 : ℝ)) (hi := (14967/100000 : ℝ)) (c := (9789961472231531649/9792500000000000000 : ℝ)) (alpha := (132745594533/97925000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (9789961472231531649/9792500000000000000 : ℝ)*(X 0 1+X 2 1)+(132745594533/97925000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4353/1024 : ℝ)) (lo := (221/2000 : ℝ)) (hi := (14967/100000 : ℝ)) (c := (9789961472231531649/9792500000000000000 : ℝ)) (alpha := (132745594533/97925000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (9789961472231531649/9792500000000000000 : ℝ)*(X 0 2+X 1 2)+(132745594533/97925000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4353/1024 : ℝ)) (lo := (221/2000 : ℝ)) (hi := (14967/100000 : ℝ)) (c := (9789961472231531649/9792500000000000000 : ℝ)) (alpha := (132745594533/97925000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-1999685623/10000000000 : ℝ)*X 0 0+(5411791427/10000000000 : ℝ)*X 0 1+(5244433671/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1394_s4_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((41785103/78125000 : ℝ)*X 1 0+(-1042473931/5000000000 : ℝ)*X 1 1+(5244433743/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1394_s4_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5348493539/10000000000 : ℝ)*X 2 0+(5244433691/10000000000 : ℝ)*X 2 1+(-2084947457/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1394_s4_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((67391919/156250000 : ℝ)*X 0 0+(4137756561/10000000000 : ℝ)*X 0 1+(2247584949/5000000000 : ℝ)*X 0 2+(67391919/156250000 : ℝ)*X 1 0+(4137756561/10000000000 : ℝ)*X 1 1+(2247584949/5000000000 : ℝ)*X 1 2+(67391919/156250000 : ℝ)*X 2 0+(4137756561/10000000000 : ℝ)*X 2 1+(2247584949/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1394_s4_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-1999697847/10000000000 : ℝ)*X 0 0+(2622523897/5000000000 : ℝ)*X 0 1+(2705587093/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1394_s4_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((331571183/625000000 : ℝ)*X 1 0+(-1918206947/10000000000 : ℝ)*X 1 1+(1352793577/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1394_s4_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5305138873/10000000000 : ℝ)*X 2 0+(5411174263/10000000000 : ℝ)*X 2 1+(-479551771/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1394_s4_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4313108821/10000000000 : ℝ)*X 0 0+(449385857/1000000000 : ℝ)*X 0 1+(2069537631/5000000000 : ℝ)*X 0 2+(4313108821/10000000000 : ℝ)*X 1 0+(449385857/1000000000 : ℝ)*X 1 1+(2069537631/5000000000 : ℝ)*X 1 2+(4313108821/10000000000 : ℝ)*X 2 0+(449385857/1000000000 : ℝ)*X 2 1+(2069537631/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1394_s4_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (574699255495090323268355409/61203125000000000000000000000000 : ℝ) := by norm_num
    linear_combination (54350147/3125000000000 : ℝ)*(base19) + (1036107789/50000000000000 : ℝ)*(base23) + (8503063/25000000000000 : ℝ)*(lower2) + (38724009/50000000000000 : ℝ)*(upper3) + (23912557/4000000000000 : ℝ)*(upper5) + (274162818614093/6250000000000 : ℝ)*(major0) + (274162818614093/6250000000000 : ℝ)*(major1) + (274162818614093/6250000000000 : ℝ)*(major2) + (2987623611332857/50000000000000 : ℝ)*(sp0) + (5975293022262689/100000000000000 : ℝ)*(sp1) + (1195058537850363/20000000000000 : ℝ)*(sp2) + (699475238173717/25000000000000 : ℝ)*(sp3) + (47538801679/100000000000000 : ℝ)*(sp4) + (7084243833/50000000000000 : ℝ)*(sp7) + (2797915121182533/100000000000000 : ℝ)*(f.failure) + (5975294761467393/100000000000000 : ℝ)*(f.sum) + (74820998668899/19585000000000000000000000000 : ℝ)*base66 + (628222668585608143/61203125000000000000000000000000 : ℝ)*base68 + (851596311975045643/61203125000000000000000000000000 : ℝ)*base70 + (599163135834451893/61203125000000000000000000000000 : ℝ)*base72 + (23888334863417/9792500000000000000000000000 : ℝ)*base74 + (408265774393234991/30601562500000000000000000000000 : ℝ)*base75 + (143437447454358759/30601562500000000000000000000000 : ℝ)*base78 + (83832541574671567/15300781250000000000000000000000 : ℝ)*base80 + (191334951828669/19585000000000000000000000000 : ℝ)*base82 + (8942669/10000000000000000000000 : ℝ)*base90 + (8942669/10000000000000000000000 : ℝ)*base92 + (8942669/10000000000000000000000 : ℝ)*base94 + (1/100000000000000 : ℝ)*base95 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (552778426383021503581684353/122406250000000000000000000000000 : ℝ) := by norm_num
    linear_combination (374279123/50000000000000 : ℝ)*(base19) + (171986739/25000000000000 : ℝ)*(base23) + (27097787/100000000000000 : ℝ)*(upper2) + (11858003/12500000000000 : ℝ)*(upper3) + (30278139/20000000000000 : ℝ)*(upper5) + (1104766803974383/25000000000000 : ℝ)*(major0) + (1104766803974383/25000000000000 : ℝ)*(major1) + (1104766803974383/25000000000000 : ℝ)*(major2) + (2414487251/12500000000000 : ℝ)*(sp1) + (13285085107/100000000000000 : ℝ)*(sp2) + (12039027594103/200000000000 : ℝ)*(sp4) + (3009746866297623/50000000000000 : ℝ)*(sp5) + (6019499824019437/100000000000000 : ℝ)*(sp6) + (352327560526557/12500000000000 : ℝ)*(sp7) + (352327560526557/12500000000000 : ℝ)*(f.failure) + (12039027594103/200000000000 : ℝ)*(f.sum) + (8054559227191/4896250000000000000000000000 : ℝ)*base65 + (969463418638852433/244812500000000000000000000000000 : ℝ)*base68 + (3010196806962852433/244812500000000000000000000000000 : ℝ)*base70 + (849297011080852433/244812500000000000000000000000000 : ℝ)*base72 + (20874815459523/9792500000000000000000000000 : ℝ)*base74 + (4750139153019352433/244812500000000000000000000000000 : ℝ)*base76 + (1716272182933227433/244812500000000000000000000000000 : ℝ)*base78 + (2408936160261102433/244812500000000000000000000000000 : ℝ)*base80 + (69486569950801/19585000000000000000000000000 : ℝ)*base82 + (12014299/1250000000000000000000 : ℝ)*base89 + (12014299/1250000000000000000000 : ℝ)*base91 + (12014299/1250000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1394_s4 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (156781207/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14967/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (221/2000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11231/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (591/4000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1394_s4 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1394_s5_0 (p : ℝ) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-249982289/1250000000 : ℝ)*x 0 + (2705134977/5000000000 : ℝ)*x 1 + (1049168281/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (249982289/1250000000 : ℝ)^2177 ≤ (6095667175569/50000000000000 : ℝ)^1665 := by
    have hnat : (249982289 : ℕ)^2177*50000000000000^1665 ≤ 6095667175569^1665*1250000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      249982289 1250000000 6095667175569 50000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2705134977/5000000000 : ℝ)^2177 ≤ (44790071451209/100000000000000 : ℝ)^1665 := by
    have hnat : (2705134977 : ℕ)^2177*100000000000000^1665 ≤ 44790071451209^1665*5000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2705134977 5000000000 44790071451209 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1049168281/2000000000 : ℝ)^2177 ≤ (68829750687/160000000000 : ℝ)^1665 := by
    have hnat : (1049168281 : ℕ)^2177*160000000000^1665 ≤ 68829750687^1665*2000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1049168281 2000000000 68829750687 160000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2177/512 : ℝ)) 2177 1665 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-249982289/1250000000 : ℝ), (2705134977/5000000000 : ℝ), (1049168281/2000000000 : ℝ)] ![(6095667175569/50000000000000 : ℝ), (44790071451209/100000000000000 : ℝ), (68829750687/160000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-249982289/1250000000 : ℝ)|^2177 ≤ (6095667175569/50000000000000 : ℝ)^1665
        have hw : |(-249982289/1250000000 : ℝ)|=(249982289/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2705134977/5000000000 : ℝ)|^2177 ≤ (44790071451209/100000000000000 : ℝ)^1665
        have hw : |(2705134977/5000000000 : ℝ)|=(2705134977/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1049168281/2000000000 : ℝ)|^2177 ≤ (68829750687/160000000000 : ℝ)^1665
        have hw : |(1049168281/2000000000 : ℝ)|=(1049168281/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1394_s5_1 (p : ℝ) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ)) (x : Fin 3 → ℝ) :
    (41782047/78125000 : ℝ)*x 0 + (-520900219/2500000000 : ℝ)*x 1 + (2622920719/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (41782047/78125000 : ℝ)^2177 ≤ (44118327970993/100000000000000 : ℝ)^1665 := by
    have hnat : (41782047 : ℕ)^2177*100000000000000^1665 ≤ 44118327970993^1665*78125000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      41782047 78125000 44118327970993 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (520900219/2500000000 : ℝ)^2177 ≤ (12863077484173/100000000000000 : ℝ)^1665 := by
    have hnat : (520900219 : ℕ)^2177*100000000000000^1665 ≤ 12863077484173^1665*2500000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      520900219 2500000000 12863077484173 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2622920719/5000000000 : ℝ)^2177 ≤ (5377324316651/12500000000000 : ℝ)^1665 := by
    have hnat : (2622920719 : ℕ)^2177*12500000000000^1665 ≤ 5377324316651^1665*5000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2622920719 5000000000 5377324316651 12500000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2177/512 : ℝ)) 2177 1665 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(41782047/78125000 : ℝ), (-520900219/2500000000 : ℝ), (2622920719/5000000000 : ℝ)] ![(44118327970993/100000000000000 : ℝ), (12863077484173/100000000000000 : ℝ), (5377324316651/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(41782047/78125000 : ℝ)|^2177 ≤ (44118327970993/100000000000000 : ℝ)^1665
        have hw : |(41782047/78125000 : ℝ)|=(41782047/78125000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-520900219/2500000000 : ℝ)|^2177 ≤ (12863077484173/100000000000000 : ℝ)^1665
        have hw : |(-520900219/2500000000 : ℝ)|=(520900219/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2622920719/5000000000 : ℝ)|^2177 ≤ (5377324316651/12500000000000 : ℝ)^1665
        have hw : |(2622920719/5000000000 : ℝ)|=(2622920719/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1394_s5_2 (p : ℝ) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ)) (x : Fin 3 → ℝ) :
    (2674051017/5000000000 : ℝ)*x 0 + (5245841411/10000000000 : ℝ)*x 1 + (-260450111/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2674051017/5000000000 : ℝ)^2177 ≤ (22059164082571/50000000000000 : ℝ)^1665 := by
    have hnat : (2674051017 : ℕ)^2177*50000000000000^1665 ≤ 22059164082571^1665*5000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2674051017 5000000000 22059164082571 50000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5245841411/10000000000 : ℝ)^2177 ≤ (10754648560927/25000000000000 : ℝ)^1665 := by
    have hnat : (5245841411 : ℕ)^2177*25000000000000^1665 ≤ 10754648560927^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5245841411 10000000000 10754648560927 25000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (260450111/1250000000 : ℝ)^2177 ≤ (3215769395259/25000000000000 : ℝ)^1665 := by
    have hnat : (260450111 : ℕ)^2177*25000000000000^1665 ≤ 3215769395259^1665*1250000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      260450111 1250000000 3215769395259 25000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2177/512 : ℝ)) 2177 1665 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2674051017/5000000000 : ℝ), (5245841411/10000000000 : ℝ), (-260450111/1250000000 : ℝ)] ![(22059164082571/50000000000000 : ℝ), (10754648560927/25000000000000 : ℝ), (3215769395259/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2674051017/5000000000 : ℝ)|^2177 ≤ (22059164082571/50000000000000 : ℝ)^1665
        have hw : |(2674051017/5000000000 : ℝ)|=(2674051017/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5245841411/10000000000 : ℝ)|^2177 ≤ (10754648560927/25000000000000 : ℝ)^1665
        have hw : |(5245841411/10000000000 : ℝ)|=(5245841411/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-260450111/1250000000 : ℝ)|^2177 ≤ (3215769395259/25000000000000 : ℝ)^1665
        have hw : |(-260450111/1250000000 : ℝ)|=(260450111/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1394_s5_3 (p : ℝ) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ)) (x : Fin 3 → ℝ) :
    (4313186837/10000000000 : ℝ)*x 0 + (414087197/1000000000 : ℝ)*x 1 + (4492029461/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4313186837/10000000000 : ℝ)^2177 ≤ (16651984659327/50000000000000 : ℝ)^1665 := by
    have hnat : (4313186837 : ℕ)^2177*50000000000000^1665 ≤ 16651984659327^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4313186837 10000000000 16651984659327 50000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (414087197/1000000000 : ℝ)^2177 ≤ (31575094400333/100000000000000 : ℝ)^1665 := by
    have hnat : (414087197 : ℕ)^2177*100000000000000^1665 ≤ 31575094400333^1665*1000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      414087197 1000000000 31575094400333 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4492029461/10000000000 : ℝ)^2177 ≤ (137191157263/390625000000 : ℝ)^1665 := by
    have hnat : (4492029461 : ℕ)^2177*390625000000^1665 ≤ 137191157263^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4492029461 10000000000 137191157263 390625000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2177/512 : ℝ)) 2177 1665 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4313186837/10000000000 : ℝ), (414087197/1000000000 : ℝ), (4492029461/10000000000 : ℝ)] ![(16651984659327/50000000000000 : ℝ), (31575094400333/100000000000000 : ℝ), (137191157263/390625000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4313186837/10000000000 : ℝ)|^2177 ≤ (16651984659327/50000000000000 : ℝ)^1665
        have hw : |(4313186837/10000000000 : ℝ)|=(4313186837/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(414087197/1000000000 : ℝ)|^2177 ≤ (31575094400333/100000000000000 : ℝ)^1665
        have hw : |(414087197/1000000000 : ℝ)|=(414087197/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4492029461/10000000000 : ℝ)|^2177 ≤ (137191157263/390625000000 : ℝ)^1665
        have hw : |(4492029461/10000000000 : ℝ)|=(4492029461/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1394_s5_4 (p : ℝ) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ)) (x : Fin 3 → ℝ) :
    (-1999870063/10000000000 : ℝ)*x 0 + (163951073/312500000 : ℝ)*x 1 + (5409673951/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1999870063/10000000000 : ℝ)^2177 ≤ (6095714007431/50000000000000 : ℝ)^1665 := by
    have hnat : (1999870063 : ℕ)^2177*50000000000000^1665 ≤ 6095714007431^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1999870063 10000000000 6095714007431 50000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (163951073/312500000 : ℝ)^2177 ≤ (10756237958577/25000000000000 : ℝ)^1665 := by
    have hnat : (163951073 : ℕ)^2177*25000000000000^1665 ≤ 10756237958577^1665*312500000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      163951073 312500000 10756237958577 25000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5409673951/10000000000 : ℝ)^2177 ≤ (11195905034599/25000000000000 : ℝ)^1665 := by
    have hnat : (5409673951 : ℕ)^2177*25000000000000^1665 ≤ 11195905034599^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5409673951 10000000000 11195905034599 25000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2177/512 : ℝ)) 2177 1665 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1999870063/10000000000 : ℝ), (163951073/312500000 : ℝ), (5409673951/10000000000 : ℝ)] ![(6095714007431/50000000000000 : ℝ), (10756237958577/25000000000000 : ℝ), (11195905034599/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1999870063/10000000000 : ℝ)|^2177 ≤ (6095714007431/50000000000000 : ℝ)^1665
        have hw : |(-1999870063/10000000000 : ℝ)|=(1999870063/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(163951073/312500000 : ℝ)|^2177 ≤ (10756237958577/25000000000000 : ℝ)^1665
        have hw : |(163951073/312500000 : ℝ)|=(163951073/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5409673951/10000000000 : ℝ)|^2177 ≤ (11195905034599/25000000000000 : ℝ)^1665
        have hw : |(5409673951/10000000000 : ℝ)|=(5409673951/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1394_s5_5 (p : ℝ) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ)) (x : Fin 3 → ℝ) :
    (2652753137/5000000000 : ℝ)*x 0 + (-383953669/2000000000 : ℝ)*x 1 + (2704836967/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2652753137/5000000000 : ℝ)^2177 ≤ (43659450645647/100000000000000 : ℝ)^1665 := by
    have hnat : (2652753137 : ℕ)^2177*100000000000000^1665 ≤ 43659450645647^1665*5000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2652753137 5000000000 43659450645647 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (383953669/2000000000 : ℝ)^2177 ≤ (2311385875651/20000000000000 : ℝ)^1665 := by
    have hnat : (383953669 : ℕ)^2177*20000000000000^1665 ≤ 2311385875651^1665*2000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      383953669 2000000000 2311385875651 20000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2704836967/5000000000 : ℝ)^2177 ≤ (22391809977193/50000000000000 : ℝ)^1665 := by
    have hnat : (2704836967 : ℕ)^2177*50000000000000^1665 ≤ 22391809977193^1665*5000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2704836967 5000000000 22391809977193 50000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2177/512 : ℝ)) 2177 1665 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2652753137/5000000000 : ℝ), (-383953669/2000000000 : ℝ), (2704836967/5000000000 : ℝ)] ![(43659450645647/100000000000000 : ℝ), (2311385875651/20000000000000 : ℝ), (22391809977193/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2652753137/5000000000 : ℝ)|^2177 ≤ (43659450645647/100000000000000 : ℝ)^1665
        have hw : |(2652753137/5000000000 : ℝ)|=(2652753137/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-383953669/2000000000 : ℝ)|^2177 ≤ (2311385875651/20000000000000 : ℝ)^1665
        have hw : |(-383953669/2000000000 : ℝ)|=(383953669/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2704836967/5000000000 : ℝ)|^2177 ≤ (22391809977193/50000000000000 : ℝ)^1665
        have hw : |(2704836967/5000000000 : ℝ)|=(2704836967/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1394_s5_6 (p : ℝ) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ)) (x : Fin 3 → ℝ) :
    (2652753143/5000000000 : ℝ)*x 0 + (2704836967/5000000000 : ℝ)*x 1 + (-1919768329/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2652753143/5000000000 : ℝ)^2177 ≤ (43659450774763/100000000000000 : ℝ)^1665 := by
    have hnat : (2652753143 : ℕ)^2177*100000000000000^1665 ≤ 43659450774763^1665*5000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2652753143 5000000000 43659450774763 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2704836967/5000000000 : ℝ)^2177 ≤ (22391809977193/50000000000000 : ℝ)^1665 := by
    have hnat : (2704836967 : ℕ)^2177*50000000000000^1665 ≤ 22391809977193^1665*5000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2704836967 5000000000 22391809977193 50000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1919768329/10000000000 : ℝ)^2177 ≤ (2889232313079/25000000000000 : ℝ)^1665 := by
    have hnat : (1919768329 : ℕ)^2177*25000000000000^1665 ≤ 2889232313079^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1919768329 10000000000 2889232313079 25000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2177/512 : ℝ)) 2177 1665 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2652753143/5000000000 : ℝ), (2704836967/5000000000 : ℝ), (-1919768329/10000000000 : ℝ)] ![(43659450774763/100000000000000 : ℝ), (22391809977193/50000000000000 : ℝ), (2889232313079/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2652753143/5000000000 : ℝ)|^2177 ≤ (43659450774763/100000000000000 : ℝ)^1665
        have hw : |(2652753143/5000000000 : ℝ)|=(2652753143/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2704836967/5000000000 : ℝ)|^2177 ≤ (22391809977193/50000000000000 : ℝ)^1665
        have hw : |(2704836967/5000000000 : ℝ)|=(2704836967/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1919768329/10000000000 : ℝ)|^2177 ≤ (2889232313079/25000000000000 : ℝ)^1665
        have hw : |(-1919768329/10000000000 : ℝ)|=(1919768329/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1394_s5_7 (p : ℝ) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ)) (x : Fin 3 → ℝ) :
    (2156605979/5000000000 : ℝ)*x 0 + (4490763211/10000000000 : ℝ)*x 1 + (4142144761/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2156605979/5000000000 : ℝ)^2177 ≤ (33304222936161/100000000000000 : ℝ)^1665 := by
    have hnat : (2156605979 : ℕ)^2177*100000000000000^1665 ≤ 33304222936161^1665*5000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2156605979 5000000000 33304222936161 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4490763211/10000000000 : ℝ)^2177 ≤ (35107992264999/100000000000000 : ℝ)^1665 := by
    have hnat : (4490763211 : ℕ)^2177*100000000000000^1665 ≤ 35107992264999^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4490763211 10000000000 35107992264999 100000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4142144761/10000000000 : ℝ)^2177 ≤ (3158778478143/10000000000000 : ℝ)^1665 := by
    have hnat : (4142144761 : ℕ)^2177*10000000000000^1665 ≤ 3158778478143^1665*10000000000^2177 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4142144761 10000000000 3158778478143 10000000000000 2177 1665 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (2177/512 : ℝ)) 2177 1665 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2156605979/5000000000 : ℝ), (4490763211/10000000000 : ℝ), (4142144761/10000000000 : ℝ)] ![(33304222936161/100000000000000 : ℝ), (35107992264999/100000000000000 : ℝ), (3158778478143/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2156605979/5000000000 : ℝ)|^2177 ≤ (33304222936161/100000000000000 : ℝ)^1665
        have hw : |(2156605979/5000000000 : ℝ)|=(2156605979/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4490763211/10000000000 : ℝ)|^2177 ≤ (35107992264999/100000000000000 : ℝ)^1665
        have hw : |(4490763211/10000000000 : ℝ)|=(4490763211/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4142144761/10000000000 : ℝ)|^2177 ≤ (3158778478143/10000000000000 : ℝ)^1665
        have hw : |(4142144761/10000000000 : ℝ)|=(4142144761/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1394_s5 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (156781207/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (591/4000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11231/100000 : ℝ)*pair X i i ≤ pair X i h) :
    (11261/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (14743/100000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (591/4000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (11231/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (591/4000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (11231/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (591/4000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (11231/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (591/4000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (11231/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (591/4000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (11231/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (591/4000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (11231/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (11231/100000 : ℝ) ^ (4353/1024 : ℝ) ≤ (9190750785780559/100000000000000000000 : ℝ) := by
    have hpowers : (11231/100000 : ℝ)^4353 ≤ (9190750785780559/100000000000000000000 : ℝ)^1024 := by
      have hnat : (11231 : ℕ)^4353*100000000000000000000^1024 ≤ 9190750785780559^1024*100000^4353 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        11231 100000 9190750785780559 100000000000000000000 4353 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (11231/100000 : ℝ)) (X := (9190750785780559/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4353 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (591/4000 : ℝ) ^ (4353/1024 : ℝ) ≤ (29490410799687129/100000000000000000000 : ℝ) := by
    have hpowers : (591/4000 : ℝ)^4353 ≤ (29490410799687129/100000000000000000000 : ℝ)^1024 := by
      have hnat : (591 : ℕ)^4353*100000000000000000000^1024 ≤ 29490410799687129^1024*4000^4353 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        591 4000 29490410799687129 100000000000000000000 4353 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (591/4000 : ℝ)) (X := (29490410799687129/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4353 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (50009190750785780559/50000000000000000000 : ℝ) ≤ (5000216188085927/5000000000000000 : ℝ) ^ (4353/1024 : ℝ) := by
    have hpowers : (50009190750785780559/50000000000000000000 : ℝ)^1024 ≤ (5000216188085927/5000000000000000 : ℝ)^4353 := by
      have hnat : (50009190750785780559 : ℕ)^1024*5000000000000000^4353 ≤ 5000216188085927^4353*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50009190750785780559 50000000000000000000 5000216188085927 5000000000000000 1024 4353 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000216188085927/5000000000000000 : ℝ)) (X := (50009190750785780559/50000000000000000000 : ℝ)) (by norm_num) 4353 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (12504835145198183461/12500000000000000000 : ℝ) ≤ (2500227450334211/2500000000000000 : ℝ) ^ (4353/1024 : ℝ) := by
    have hpowers : (12504835145198183461/12500000000000000000 : ℝ)^1024 ≤ (2500227450334211/2500000000000000 : ℝ)^4353 := by
      have hnat : (12504835145198183461 : ℕ)^1024*2500000000000000^4353 ≤ 2500227450334211^4353*12500000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12504835145198183461 12500000000000000000 2500227450334211 2500000000000000 1024 4353 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2500227450334211/2500000000000000 : ℝ)) (X := (12504835145198183461/12500000000000000000 : ℝ)) (by norm_num) 4353 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (50029490410799687129/50000000000000000000 : ℝ) ≤ (5000693613250917/5000000000000000 : ℝ) ^ (4353/1024 : ℝ) := by
    have hpowers : (50029490410799687129/50000000000000000000 : ℝ)^1024 ≤ (5000693613250917/5000000000000000 : ℝ)^4353 := by
      have hnat : (50029490410799687129 : ℕ)^1024*5000000000000000^4353 ≤ 5000693613250917^4353*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50029490410799687129 50000000000000000000 5000693613250917 5000000000000000 1024 4353 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000693613250917/5000000000000000 : ℝ)) (X := (50029490410799687129/50000000000000000000 : ℝ)) (by norm_num) 4353 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(9190750785780559/100000000000000000000 : ℝ) ≤ ((8857702104274261299/8860000000000000000 : ℝ)+2*(47742516499/35440000000000 : ℝ)*(11231/100000 : ℝ))^(4353/1024 : ℝ) := by
    rw [show (8857702104274261299/8860000000000000000 : ℝ)+2*(47742516499/35440000000000 : ℝ)*(11231/100000 : ℝ)=(5000216188085927/5000000000000000 : ℝ) by norm_num, show 1+2*(9190750785780559/100000000000000000000 : ℝ)=(50009190750785780559/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(29490410799687129/100000000000000000000 : ℝ)+(9190750785780559/100000000000000000000 : ℝ) ≤ ((8857702104274261299/8860000000000000000 : ℝ)+(47742516499/35440000000000 : ℝ)*((591/4000 : ℝ)+(11231/100000 : ℝ)))^(4353/1024 : ℝ) := by
    rw [show (8857702104274261299/8860000000000000000 : ℝ)+(47742516499/35440000000000 : ℝ)*((591/4000 : ℝ)+(11231/100000 : ℝ))=(2500227450334211/2500000000000000 : ℝ) by norm_num, show 1+(29490410799687129/100000000000000000000 : ℝ)+(9190750785780559/100000000000000000000 : ℝ)=(12504835145198183461/12500000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(29490410799687129/100000000000000000000 : ℝ) ≤ ((8857702104274261299/8860000000000000000 : ℝ)+2*(47742516499/35440000000000 : ℝ)*(591/4000 : ℝ))^(4353/1024 : ℝ) := by
    rw [show (8857702104274261299/8860000000000000000 : ℝ)+2*(47742516499/35440000000000 : ℝ)*(591/4000 : ℝ)=(5000693613250917/5000000000000000 : ℝ) by norm_num, show 1+2*(29490410799687129/100000000000000000000 : ℝ)=(50029490410799687129/50000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (8857702104274261299/8860000000000000000 : ℝ)*(X 1 0+X 2 0)+(47742516499/35440000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4353/1024 : ℝ)) (lo := (11231/100000 : ℝ)) (hi := (591/4000 : ℝ)) (c := (8857702104274261299/8860000000000000000 : ℝ)) (alpha := (47742516499/35440000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (8857702104274261299/8860000000000000000 : ℝ)*(X 0 1+X 2 1)+(47742516499/35440000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4353/1024 : ℝ)) (lo := (11231/100000 : ℝ)) (hi := (591/4000 : ℝ)) (c := (8857702104274261299/8860000000000000000 : ℝ)) (alpha := (47742516499/35440000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (8857702104274261299/8860000000000000000 : ℝ)*(X 0 2+X 1 2)+(47742516499/35440000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4353/1024 : ℝ)) (lo := (11231/100000 : ℝ)) (hi := (591/4000 : ℝ)) (c := (8857702104274261299/8860000000000000000 : ℝ)) (alpha := (47742516499/35440000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-249982289/1250000000 : ℝ)*X 0 0+(2705134977/5000000000 : ℝ)*X 0 1+(1049168281/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1394_s5_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((41782047/78125000 : ℝ)*X 1 0+(-520900219/2500000000 : ℝ)*X 1 1+(2622920719/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1394_s5_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((2674051017/5000000000 : ℝ)*X 2 0+(5245841411/10000000000 : ℝ)*X 2 1+(-260450111/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1394_s5_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((4313186837/10000000000 : ℝ)*X 0 0+(414087197/1000000000 : ℝ)*X 0 1+(4492029461/10000000000 : ℝ)*X 0 2+(4313186837/10000000000 : ℝ)*X 1 0+(414087197/1000000000 : ℝ)*X 1 1+(4492029461/10000000000 : ℝ)*X 1 2+(4313186837/10000000000 : ℝ)*X 2 0+(414087197/1000000000 : ℝ)*X 2 1+(4492029461/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1394_s5_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-1999870063/10000000000 : ℝ)*X 0 0+(163951073/312500000 : ℝ)*X 0 1+(5409673951/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1394_s5_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((2652753137/5000000000 : ℝ)*X 1 0+(-383953669/2000000000 : ℝ)*X 1 1+(2704836967/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1394_s5_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((2652753143/5000000000 : ℝ)*X 2 0+(2704836967/5000000000 : ℝ)*X 2 1+(-1919768329/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1394_s5_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((2156605979/5000000000 : ℝ)*X 0 0+(4490763211/10000000000 : ℝ)*X 0 1+(4142144761/10000000000 : ℝ)*X 0 2+(2156605979/5000000000 : ℝ)*X 1 0+(4490763211/10000000000 : ℝ)*X 1 1+(4142144761/10000000000 : ℝ)*X 1 2+(2156605979/5000000000 : ℝ)*X 2 0+(4490763211/10000000000 : ℝ)*X 2 1+(4142144761/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1394_s5_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (1153834327434097259481218283/110750000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (954709103/50000000000000 : ℝ)*(base19) + (1793119313/100000000000000 : ℝ)*(base23) + (9143123/12500000000000 : ℝ)*(lower2) + (270322521/100000000000000 : ℝ)*(upper3) + (158822029/100000000000000 : ℝ)*(upper5) + (2232378704762939/50000000000000 : ℝ)*(major0) + (2232378704762939/50000000000000 : ℝ)*(major1) + (2232378704762939/50000000000000 : ℝ)*(major2) + (6081711207264247/100000000000000 : ℝ)*(sp0) + (6081749431199539/100000000000000 : ℝ)*(sp1) + (95027336679663/1562500000000 : ℝ)*(sp2) + (1423871451052763/50000000000000 : ℝ)*(sp3) + (40133353497/100000000000000 : ℝ)*(sp4) + (10114524761/50000000000000 : ℝ)*(sp7) + (355970391394381/12500000000000 : ℝ)*(f.failure) + (1216350268123549/20000000000000 : ℝ)*(f.sum) + (1893313340657/886000000000000000000000000 : ℝ)*base66 + (1149557318678552239/443000000000000000000000000000000 : ℝ)*base68 + (4915329566147447761/443000000000000000000000000000000 : ℝ)*base69 + (1860469086388552239/443000000000000000000000000000000 : ℝ)*base72 + (1388137185133/886000000000000000000000000 : ℝ)*base73 + (3523064410052552239/443000000000000000000000000000000 : ℝ)*base76 + (73779234740552239/443000000000000000000000000000000 : ℝ)*base78 + (473610164124552239/443000000000000000000000000000000 : ℝ)*base80 + (5027911203329/886000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base84 + (8802133/1250000000000000000000 : ℝ)*base90 + (8802133/1250000000000000000000 : ℝ)*base92 + (8802133/1250000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (271381549449166214814669789/110750000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (243845963/50000000000000 : ℝ)*(base19) + (4423641/781250000000 : ℝ)*(base23) + (52564341/100000000000000 : ℝ)*(upper3) + (273039/1000000000000 : ℝ)*(lower4) + (28586493/50000000000000 : ℝ)*(upper5) + (2248607273940163/50000000000000 : ℝ)*(major0) + (2248607273940163/50000000000000 : ℝ)*(major1) + (2248607273940163/50000000000000 : ℝ)*(major2) + (9820274993/100000000000000 : ℝ)*(sp1) + (11466276517/100000000000000 : ℝ)*(sp2) + (612596369611673/10000000000000 : ℝ)*(sp4) + (612595338814981/10000000000000 : ℝ)*(sp5) + (1225190332722833/20000000000000 : ℝ)*(sp6) + (1434232658981993/50000000000000 : ℝ)*(sp7) + (1434232658981993/50000000000000 : ℝ)*(f.failure) + (612596369611673/10000000000000 : ℝ)*(f.sum) + (6616757979509/886000000000000000000000000 : ℝ)*base65 + (1609590867868901737/443000000000000000000000000000000 : ℝ)*base67 + (2873196426118901737/443000000000000000000000000000000 : ℝ)*base69 + (8470385873998901737/443000000000000000000000000000000 : ℝ)*base71 + (1768415244329/886000000000000000000000000 : ℝ)*base73 + (3607552102026901737/443000000000000000000000000000000 : ℝ)*base75 + (3634738331578901737/443000000000000000000000000000000 : ℝ)*base77 + (761823269562098263/443000000000000000000000000000000 : ℝ)*base80 + (1007527980347/886000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base86 + (46194449/5000000000000000000000 : ℝ)*base90 + (46194449/5000000000000000000000 : ℝ)*base92 + (46194449/5000000000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1394_s5 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (156781207/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (591/4000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11231/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11261/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14743/100000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1394_s5 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1394_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (156781207/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (15913/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2543/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11261/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14743/100000 : ℝ)*pair X i i := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1394_s3 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_w1394_s4 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_w1394_s5 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  exact h2
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (4353/1024 : ℝ) ≤ p) (hpb : p ≤ (2177/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (156781207/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (15913/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2543/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11261/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14743/100000 : ℝ)*pair X i i := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1394_b1 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution

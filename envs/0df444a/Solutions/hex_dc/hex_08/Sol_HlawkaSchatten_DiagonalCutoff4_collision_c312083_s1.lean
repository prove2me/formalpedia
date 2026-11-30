-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c312083_s1
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T00:21:40.184405+00:00
-- url     : https://prove2.me/submissions/13797c0c-840b-420e-abb5-f08eb0bac801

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
theorem collision_support_c312083_s1_s1_0 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-52991521/250000000 : ℝ)*x 0 + (307737923/625000000 : ℝ)*x 1 + (1361716377/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (52991521/250000000 : ℝ)^73 ≤ (3428373859061/25000000000000 : ℝ)^57 := by
    have hnat : (52991521 : ℕ)^73*25000000000000^57 ≤ 3428373859061^57*250000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      52991521 250000000 3428373859061 25000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (307737923/625000000 : ℝ)^73 ≤ (20178986808979/50000000000000 : ℝ)^57 := by
    have hnat : (307737923 : ℕ)^73*50000000000000^57 ≤ 20178986808979^57*625000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      307737923 625000000 20178986808979 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1361716377/2500000000 : ℝ)^73 ≤ (229642654637/500000000000 : ℝ)^57 := by
    have hnat : (1361716377 : ℕ)^73*500000000000^57 ≤ 229642654637^57*2500000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1361716377 2500000000 229642654637 500000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-52991521/250000000 : ℝ), (307737923/625000000 : ℝ), (1361716377/2500000000 : ℝ)] ![(3428373859061/25000000000000 : ℝ), (20178986808979/50000000000000 : ℝ), (229642654637/500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-52991521/250000000 : ℝ)|^73 ≤ (3428373859061/25000000000000 : ℝ)^57
        have hw : |(-52991521/250000000 : ℝ)|=(52991521/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(307737923/625000000 : ℝ)|^73 ≤ (20178986808979/50000000000000 : ℝ)^57
        have hw : |(307737923/625000000 : ℝ)|=(307737923/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1361716377/2500000000 : ℝ)|^73 ≤ (229642654637/500000000000 : ℝ)^57
        have hw : |(1361716377/2500000000 : ℝ)|=(1361716377/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312083_s1_s1_2 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3553257591/10000000000 : ℝ)*x 0 + (6625129989/10000000000 : ℝ)*x 1 + (-1101249983/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3553257591/10000000000 : ℝ)^73 ≤ (26575828757999/100000000000000 : ℝ)^57 := by
    have hnat : (3553257591 : ℕ)^73*100000000000000^57 ≤ 26575828757999^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3553257591 10000000000 26575828757999 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6625129989/10000000000 : ℝ)^73 ≤ (59020564539003/100000000000000 : ℝ)^57 := by
    have hnat : (6625129989 : ℕ)^73*100000000000000^57 ≤ 59020564539003^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6625129989 10000000000 59020564539003 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1101249983/5000000000 : ℝ)^73 ≤ (14403606682791/100000000000000 : ℝ)^57 := by
    have hnat : (1101249983 : ℕ)^73*100000000000000^57 ≤ 14403606682791^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1101249983 5000000000 14403606682791 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3553257591/10000000000 : ℝ), (6625129989/10000000000 : ℝ), (-1101249983/5000000000 : ℝ)] ![(26575828757999/100000000000000 : ℝ), (59020564539003/100000000000000 : ℝ), (14403606682791/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3553257591/10000000000 : ℝ)|^73 ≤ (26575828757999/100000000000000 : ℝ)^57
        have hw : |(3553257591/10000000000 : ℝ)|=(3553257591/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(6625129989/10000000000 : ℝ)|^73 ≤ (59020564539003/100000000000000 : ℝ)^57
        have hw : |(6625129989/10000000000 : ℝ)|=(6625129989/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1101249983/5000000000 : ℝ)|^73 ≤ (14403606682791/100000000000000 : ℝ)^57
        have hw : |(-1101249983/5000000000 : ℝ)|=(1101249983/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312083_s1_s1_6 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3041013903/10000000000 : ℝ)*x 0 + (462488133/1000000000 : ℝ)*x 1 + (19932107/40000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3041013903/10000000000 : ℝ)^73 ≤ (21772122297599/100000000000000 : ℝ)^57 := by
    have hnat : (3041013903 : ℕ)^73*100000000000000^57 ≤ 21772122297599^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3041013903 10000000000 21772122297599 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (462488133/1000000000 : ℝ)^73 ≤ (9311802397747/25000000000000 : ℝ)^57 := by
    have hnat : (462488133 : ℕ)^73*25000000000000^57 ≤ 9311802397747^57*1000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      462488133 1000000000 9311802397747 25000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (19932107/40000000 : ℝ)^73 ≤ (20490334048223/50000000000000 : ℝ)^57 := by
    have hnat : (19932107 : ℕ)^73*50000000000000^57 ≤ 20490334048223^57*40000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      19932107 40000000 20490334048223 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3041013903/10000000000 : ℝ), (462488133/1000000000 : ℝ), (19932107/40000000 : ℝ)] ![(21772122297599/100000000000000 : ℝ), (9311802397747/25000000000000 : ℝ), (20490334048223/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3041013903/10000000000 : ℝ)|^73 ≤ (21772122297599/100000000000000 : ℝ)^57
        have hw : |(3041013903/10000000000 : ℝ)|=(3041013903/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(462488133/1000000000 : ℝ)|^73 ≤ (9311802397747/25000000000000 : ℝ)^57
        have hw : |(462488133/1000000000 : ℝ)|=(462488133/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(19932107/40000000 : ℝ)|^73 ≤ (20490334048223/50000000000000 : ℝ)^57
        have hw : |(19932107/40000000 : ℝ)|=(19932107/40000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312083_s1_s1_7 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-48324121/200000000 : ℝ)*x 0 + (4542668467/10000000000 : ℝ)*x 1 + (2790468147/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (48324121/200000000 : ℝ)^73 ≤ (16217301462911/100000000000000 : ℝ)^57 := by
    have hnat : (48324121 : ℕ)^73*100000000000000^57 ≤ 16217301462911^57*200000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      48324121 200000000 16217301462911 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4542668467/10000000000 : ℝ)^73 ≤ (455017042877/1250000000000 : ℝ)^57 := by
    have hnat : (4542668467 : ℕ)^73*1250000000000^57 ≤ 455017042877^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4542668467 10000000000 455017042877 1250000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2790468147/5000000000 : ℝ)^73 ≤ (47381335088957/100000000000000 : ℝ)^57 := by
    have hnat : (2790468147 : ℕ)^73*100000000000000^57 ≤ 47381335088957^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2790468147 5000000000 47381335088957 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-48324121/200000000 : ℝ), (4542668467/10000000000 : ℝ), (2790468147/5000000000 : ℝ)] ![(16217301462911/100000000000000 : ℝ), (455017042877/1250000000000 : ℝ), (47381335088957/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-48324121/200000000 : ℝ)|^73 ≤ (16217301462911/100000000000000 : ℝ)^57
        have hw : |(-48324121/200000000 : ℝ)|=(48324121/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4542668467/10000000000 : ℝ)|^73 ≤ (455017042877/1250000000000 : ℝ)^57
        have hw : |(4542668467/10000000000 : ℝ)|=(4542668467/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2790468147/5000000000 : ℝ)|^73 ≤ (47381335088957/100000000000000 : ℝ)^57
        have hw : |(2790468147/5000000000 : ℝ)|=(2790468147/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312083_s1_s1_8 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1543466159/2500000000 : ℝ)*x 0 + (415621/2000000000 : ℝ)*x 1 + (2730261101/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1543466159/2500000000 : ℝ)^73 ≤ (53922015216163/100000000000000 : ℝ)^57 := by
    have hnat : (1543466159 : ℕ)^73*100000000000000^57 ≤ 53922015216163^57*2500000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1543466159 2500000000 53922015216163 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (415621/2000000000 : ℝ)^73 ≤ (240403233/12500000000000 : ℝ)^57 := by
    have hnat : (415621 : ℕ)^73*12500000000000^57 ≤ 240403233^57*2000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      415621 2000000000 240403233 12500000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2730261101/5000000000 : ℝ)^73 ≤ (1151901538901/2500000000000 : ℝ)^57 := by
    have hnat : (2730261101 : ℕ)^73*2500000000000^57 ≤ 1151901538901^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2730261101 5000000000 1151901538901 2500000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1543466159/2500000000 : ℝ), (415621/2000000000 : ℝ), (2730261101/5000000000 : ℝ)] ![(53922015216163/100000000000000 : ℝ), (240403233/12500000000000 : ℝ), (1151901538901/2500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1543466159/2500000000 : ℝ)|^73 ≤ (53922015216163/100000000000000 : ℝ)^57
        have hw : |(1543466159/2500000000 : ℝ)|=(1543466159/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(415621/2000000000 : ℝ)|^73 ≤ (240403233/12500000000000 : ℝ)^57
        have hw : |(415621/2000000000 : ℝ)|=(415621/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2730261101/5000000000 : ℝ)|^73 ≤ (1151901538901/2500000000000 : ℝ)^57
        have hw : |(2730261101/5000000000 : ℝ)|=(2730261101/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312083_s1_s1_9 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2521354659/10000000000 : ℝ)*x 0 + (3921555369/5000000000 : ℝ)*x 1 + (-200767313/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2521354659/10000000000 : ℝ)^73 ≤ (8563307510319/50000000000000 : ℝ)^57 := by
    have hnat : (2521354659 : ℕ)^73*50000000000000^57 ≤ 8563307510319^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2521354659 10000000000 8563307510319 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3921555369/5000000000 : ℝ)^73 ≤ (73260696085501/100000000000000 : ℝ)^57 := by
    have hnat : (3921555369 : ℕ)^73*100000000000000^57 ≤ 73260696085501^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3921555369 5000000000 73260696085501 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (200767313/1250000000 : ℝ)^73 ≤ (9612688883357/100000000000000 : ℝ)^57 := by
    have hnat : (200767313 : ℕ)^73*100000000000000^57 ≤ 9612688883357^57*1250000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      200767313 1250000000 9612688883357 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2521354659/10000000000 : ℝ), (3921555369/5000000000 : ℝ), (-200767313/1250000000 : ℝ)] ![(8563307510319/50000000000000 : ℝ), (73260696085501/100000000000000 : ℝ), (9612688883357/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2521354659/10000000000 : ℝ)|^73 ≤ (8563307510319/50000000000000 : ℝ)^57
        have hw : |(2521354659/10000000000 : ℝ)|=(2521354659/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3921555369/5000000000 : ℝ)|^73 ≤ (73260696085501/100000000000000 : ℝ)^57
        have hw : |(3921555369/5000000000 : ℝ)|=(3921555369/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-200767313/1250000000 : ℝ)|^73 ≤ (9612688883357/100000000000000 : ℝ)^57
        have hw : |(-200767313/1250000000 : ℝ)|=(200767313/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312083_s1_s1_13 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (94788383/312500000 : ℝ)*x 0 + (5035012737/10000000000 : ℝ)*x 1 + (2289285717/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (94788383/312500000 : ℝ)^73 ≤ (10850379994217/50000000000000 : ℝ)^57 := by
    have hnat : (94788383 : ℕ)^73*50000000000000^57 ≤ 10850379994217^57*312500000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      94788383 312500000 10850379994217 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5035012737/10000000000 : ℝ)^73 ≤ (20764506602091/50000000000000 : ℝ)^57 := by
    have hnat : (5035012737 : ℕ)^73*50000000000000^57 ≤ 20764506602091^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5035012737 10000000000 20764506602091 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2289285717/5000000000 : ℝ)^73 ≤ (7354045358991/20000000000000 : ℝ)^57 := by
    have hnat : (2289285717 : ℕ)^73*20000000000000^57 ≤ 7354045358991^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2289285717 5000000000 7354045358991 20000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(94788383/312500000 : ℝ), (5035012737/10000000000 : ℝ), (2289285717/5000000000 : ℝ)] ![(10850379994217/50000000000000 : ℝ), (20764506602091/50000000000000 : ℝ), (7354045358991/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(94788383/312500000 : ℝ)|^73 ≤ (10850379994217/50000000000000 : ℝ)^57
        have hw : |(94788383/312500000 : ℝ)|=(94788383/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5035012737/10000000000 : ℝ)|^73 ≤ (20764506602091/50000000000000 : ℝ)^57
        have hw : |(5035012737/10000000000 : ℝ)|=(5035012737/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2289285717/5000000000 : ℝ)|^73 ≤ (7354045358991/20000000000000 : ℝ)^57
        have hw : |(2289285717/5000000000 : ℝ)|=(2289285717/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312083_s1_s1_14 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-934240047/10000000000 : ℝ)*x 0 + (132537099/400000000 : ℝ)*x 1 + (3822400921/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (934240047/10000000000 : ℝ)^73 ≤ (2401233386693/50000000000000 : ℝ)^57 := by
    have hnat : (934240047 : ℕ)^73*50000000000000^57 ≤ 2401233386693^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      934240047 10000000000 2401233386693 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (132537099/400000000 : ℝ)^73 ≤ (4860136968407/20000000000000 : ℝ)^57 := by
    have hnat : (132537099 : ℕ)^73*20000000000000^57 ≤ 4860136968407^57*400000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      132537099 400000000 4860136968407 20000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3822400921/5000000000 : ℝ)^73 ≤ (70896848372497/100000000000000 : ℝ)^57 := by
    have hnat : (3822400921 : ℕ)^73*100000000000000^57 ≤ 70896848372497^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3822400921 5000000000 70896848372497 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-934240047/10000000000 : ℝ), (132537099/400000000 : ℝ), (3822400921/5000000000 : ℝ)] ![(2401233386693/50000000000000 : ℝ), (4860136968407/20000000000000 : ℝ), (70896848372497/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-934240047/10000000000 : ℝ)|^73 ≤ (2401233386693/50000000000000 : ℝ)^57
        have hw : |(-934240047/10000000000 : ℝ)|=(934240047/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(132537099/400000000 : ℝ)|^73 ≤ (4860136968407/20000000000000 : ℝ)^57
        have hw : |(132537099/400000000 : ℝ)|=(132537099/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3822400921/5000000000 : ℝ)|^73 ≤ (70896848372497/100000000000000 : ℝ)^57
        have hw : |(3822400921/5000000000 : ℝ)|=(3822400921/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312083_s1_s1_15 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (529380823/625000000 : ℝ)*x 0 + (-47034373/5000000000 : ℝ)*x 1 + (2723259637/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (529380823/625000000 : ℝ)^73 ≤ (10105464672099/12500000000000 : ℝ)^57 := by
    have hnat : (529380823 : ℕ)^73*12500000000000^57 ≤ 10105464672099^57*625000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      529380823 625000000 10105464672099 12500000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (47034373/5000000000 : ℝ)^73 ≤ (25385627923/10000000000000 : ℝ)^57 := by
    have hnat : (47034373 : ℕ)^73*10000000000000^57 ≤ 25385627923^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      47034373 5000000000 25385627923 10000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2723259637/10000000000 : ℝ)^73 ≤ (3780485266731/20000000000000 : ℝ)^57 := by
    have hnat : (2723259637 : ℕ)^73*20000000000000^57 ≤ 3780485266731^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2723259637 10000000000 3780485266731 20000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(529380823/625000000 : ℝ), (-47034373/5000000000 : ℝ), (2723259637/10000000000 : ℝ)] ![(10105464672099/12500000000000 : ℝ), (25385627923/10000000000000 : ℝ), (3780485266731/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(529380823/625000000 : ℝ)|^73 ≤ (10105464672099/12500000000000 : ℝ)^57
        have hw : |(529380823/625000000 : ℝ)|=(529380823/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-47034373/5000000000 : ℝ)|^73 ≤ (25385627923/10000000000000 : ℝ)^57
        have hw : |(-47034373/5000000000 : ℝ)|=(47034373/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2723259637/10000000000 : ℝ)|^73 ≤ (3780485266731/20000000000000 : ℝ)^57
        have hw : |(2723259637/10000000000 : ℝ)|=(2723259637/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312083_s1_s1_16 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3799899269/10000000000 : ℝ)*x 0 + (1422543017/2000000000 : ℝ)*x 1 + (-1168922361/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3799899269/10000000000 : ℝ)^73 ≤ (28960987814271/100000000000000 : ℝ)^57 := by
    have hnat : (3799899269 : ℕ)^73*100000000000000^57 ≤ 28960987814271^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3799899269 10000000000 28960987814271 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1422543017/2000000000 : ℝ)^73 ≤ (16160005409367/25000000000000 : ℝ)^57 := by
    have hnat : (1422543017 : ℕ)^73*25000000000000^57 ≤ 16160005409367^57*2000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1422543017 2000000000 16160005409367 25000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1168922361/10000000000 : ℝ)^73 ≤ (31994952671/500000000000 : ℝ)^57 := by
    have hnat : (1168922361 : ℕ)^73*500000000000^57 ≤ 31994952671^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1168922361 10000000000 31994952671 500000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3799899269/10000000000 : ℝ), (1422543017/2000000000 : ℝ), (-1168922361/10000000000 : ℝ)] ![(28960987814271/100000000000000 : ℝ), (16160005409367/25000000000000 : ℝ), (31994952671/500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3799899269/10000000000 : ℝ)|^73 ≤ (28960987814271/100000000000000 : ℝ)^57
        have hw : |(3799899269/10000000000 : ℝ)|=(3799899269/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1422543017/2000000000 : ℝ)|^73 ≤ (16160005409367/25000000000000 : ℝ)^57
        have hw : |(1422543017/2000000000 : ℝ)|=(1422543017/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1168922361/10000000000 : ℝ)|^73 ≤ (31994952671/500000000000 : ℝ)^57
        have hw : |(-1168922361/10000000000 : ℝ)|=(1168922361/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312083_s1_s1_20 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (501534229/2000000000 : ℝ)*x 0 + (3541021249/10000000000 : ℝ)*x 1 + (3203066311/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (501534229/2000000000 : ℝ)^73 ≤ (17007668460747/100000000000000 : ℝ)^57 := by
    have hnat : (501534229 : ℕ)^73*100000000000000^57 ≤ 17007668460747^57*2000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      501534229 2000000000 17007668460747 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3541021249/10000000000 : ℝ)^73 ≤ (6614669196371/25000000000000 : ℝ)^57 := by
    have hnat : (3541021249 : ℕ)^73*25000000000000^57 ≤ 6614669196371^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3541021249 10000000000 6614669196371 25000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3203066311/5000000000 : ℝ)^73 ≤ (2826682737021/5000000000000 : ℝ)^57 := by
    have hnat : (3203066311 : ℕ)^73*5000000000000^57 ≤ 2826682737021^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3203066311 5000000000 2826682737021 5000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(501534229/2000000000 : ℝ), (3541021249/10000000000 : ℝ), (3203066311/5000000000 : ℝ)] ![(17007668460747/100000000000000 : ℝ), (6614669196371/25000000000000 : ℝ), (2826682737021/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(501534229/2000000000 : ℝ)|^73 ≤ (17007668460747/100000000000000 : ℝ)^57
        have hw : |(501534229/2000000000 : ℝ)|=(501534229/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3541021249/10000000000 : ℝ)|^73 ≤ (6614669196371/25000000000000 : ℝ)^57
        have hw : |(3541021249/10000000000 : ℝ)|=(3541021249/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3203066311/5000000000 : ℝ)|^73 ≤ (2826682737021/5000000000000 : ℝ)^57
        have hw : |(3203066311/5000000000 : ℝ)|=(3203066311/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312083_s1_s1_21 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-204682421/1250000000 : ℝ)*x 0 + (5790150401/10000000000 : ℝ)*x 1 + (2467647459/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (204682421/1250000000 : ℝ)^73 ≤ (985341607567/10000000000000 : ℝ)^57 := by
    have hnat : (204682421 : ℕ)^73*10000000000000^57 ≤ 985341607567^57*1250000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      204682421 1250000000 985341607567 10000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5790150401/10000000000 : ℝ)^73 ≤ (49667976608739/100000000000000 : ℝ)^57 := by
    have hnat : (5790150401 : ℕ)^73*100000000000000^57 ≤ 49667976608739^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5790150401 10000000000 49667976608739 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2467647459/5000000000 : ℝ)^73 ≤ (8095721459033/20000000000000 : ℝ)^57 := by
    have hnat : (2467647459 : ℕ)^73*20000000000000^57 ≤ 8095721459033^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2467647459 5000000000 8095721459033 20000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-204682421/1250000000 : ℝ), (5790150401/10000000000 : ℝ), (2467647459/5000000000 : ℝ)] ![(985341607567/10000000000000 : ℝ), (49667976608739/100000000000000 : ℝ), (8095721459033/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-204682421/1250000000 : ℝ)|^73 ≤ (985341607567/10000000000000 : ℝ)^57
        have hw : |(-204682421/1250000000 : ℝ)|=(204682421/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5790150401/10000000000 : ℝ)|^73 ≤ (49667976608739/100000000000000 : ℝ)^57
        have hw : |(5790150401/10000000000 : ℝ)|=(5790150401/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2467647459/5000000000 : ℝ)|^73 ≤ (8095721459033/20000000000000 : ℝ)^57
        have hw : |(2467647459/5000000000 : ℝ)|=(2467647459/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312083_s1_s1_22 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1944239223/2500000000 : ℝ)*x 0 + (231799/2500000000 : ℝ)*x 1 + (114137113/312500000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1944239223/2500000000 : ℝ)^73 ≤ (7247025350931/10000000000000 : ℝ)^57 := by
    have hnat : (1944239223 : ℕ)^73*10000000000000^57 ≤ 7247025350931^57*2500000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1944239223 2500000000 7247025350931 10000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (231799/2500000000 : ℝ)^73 ≤ (17103679/2500000000000 : ℝ)^57 := by
    have hnat : (231799 : ℕ)^73*2500000000000^57 ≤ 17103679^57*2500000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      231799 2500000000 17103679 2500000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (114137113/312500000 : ℝ)^73 ≤ (27529062336327/100000000000000 : ℝ)^57 := by
    have hnat : (114137113 : ℕ)^73*100000000000000^57 ≤ 27529062336327^57*312500000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      114137113 312500000 27529062336327 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1944239223/2500000000 : ℝ), (231799/2500000000 : ℝ), (114137113/312500000 : ℝ)] ![(7247025350931/10000000000000 : ℝ), (17103679/2500000000000 : ℝ), (27529062336327/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1944239223/2500000000 : ℝ)|^73 ≤ (7247025350931/10000000000000 : ℝ)^57
        have hw : |(1944239223/2500000000 : ℝ)|=(1944239223/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(231799/2500000000 : ℝ)|^73 ≤ (17103679/2500000000000 : ℝ)^57
        have hw : |(231799/2500000000 : ℝ)|=(231799/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(114137113/312500000 : ℝ)|^73 ≤ (27529062336327/100000000000000 : ℝ)^57
        have hw : |(114137113/312500000 : ℝ)|=(114137113/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312083_s1_s1_23 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1582512513/5000000000 : ℝ)*x 0 + (6919039127/10000000000 : ℝ)*x 1 + (-1118301201/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1582512513/5000000000 : ℝ)^73 ≤ (2864455965677/12500000000000 : ℝ)^57 := by
    have hnat : (1582512513 : ℕ)^73*12500000000000^57 ≤ 2864455965677^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1582512513 5000000000 2864455965677 12500000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6919039127/10000000000 : ℝ)^73 ≤ (62394507091493/100000000000000 : ℝ)^57 := by
    have hnat : (6919039127 : ℕ)^73*100000000000000^57 ≤ 62394507091493^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6919039127 10000000000 62394507091493 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1118301201/5000000000 : ℝ)^73 ≤ (734492258543/5000000000000 : ℝ)^57 := by
    have hnat : (1118301201 : ℕ)^73*5000000000000^57 ≤ 734492258543^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1118301201 5000000000 734492258543 5000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1582512513/5000000000 : ℝ), (6919039127/10000000000 : ℝ), (-1118301201/5000000000 : ℝ)] ![(2864455965677/12500000000000 : ℝ), (62394507091493/100000000000000 : ℝ), (734492258543/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1582512513/5000000000 : ℝ)|^73 ≤ (2864455965677/12500000000000 : ℝ)^57
        have hw : |(1582512513/5000000000 : ℝ)|=(1582512513/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(6919039127/10000000000 : ℝ)|^73 ≤ (62394507091493/100000000000000 : ℝ)^57
        have hw : |(6919039127/10000000000 : ℝ)|=(6919039127/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1118301201/5000000000 : ℝ)|^73 ≤ (734492258543/5000000000000 : ℝ)^57
        have hw : |(-1118301201/5000000000 : ℝ)|=(1118301201/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c312083_s1_s1_27 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4507228737/10000000000 : ℝ)*x 0 + (106600911/250000000 : ℝ)*x 1 + (39460377/100000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4507228737/10000000000 : ℝ)^73 ≤ (18019030487679/50000000000000 : ℝ)^57 := by
    have hnat : (4507228737 : ℕ)^73*50000000000000^57 ≤ 18019030487679^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4507228737 10000000000 18019030487679 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (106600911/250000000 : ℝ)^73 ≤ (3356688083237/10000000000000 : ℝ)^57 := by
    have hnat : (106600911 : ℕ)^73*10000000000000^57 ≤ 3356688083237^57*250000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      106600911 250000000 3356688083237 10000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (39460377/100000000 : ℝ)^73 ≤ (30395058175159/100000000000000 : ℝ)^57 := by
    have hnat : (39460377 : ℕ)^73*100000000000000^57 ≤ 30395058175159^57*100000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      39460377 100000000 30395058175159 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4507228737/10000000000 : ℝ), (106600911/250000000 : ℝ), (39460377/100000000 : ℝ)] ![(18019030487679/50000000000000 : ℝ), (3356688083237/10000000000000 : ℝ), (30395058175159/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4507228737/10000000000 : ℝ)|^73 ≤ (18019030487679/50000000000000 : ℝ)^57
        have hw : |(4507228737/10000000000 : ℝ)|=(4507228737/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(106600911/250000000 : ℝ)|^73 ≤ (3356688083237/10000000000000 : ℝ)^57
        have hw : |(106600911/250000000 : ℝ)|=(106600911/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(39460377/100000000 : ℝ)|^73 ≤ (30395058175159/100000000000000 : ℝ)^57
        have hw : |(39460377/100000000 : ℝ)|=(39460377/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c312083_s1 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (166913/100000 : ℝ) (178281/100000 : ℝ) (78337/100000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![true, true, true]])
    (hprev0 : (0 : ℝ) ≤ ((74003/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(74003/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1893/2500 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(1893/2500 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(40709/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(40709/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((47343/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(47343/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((20729/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(20729/50000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(3251/6250 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(3251/6250 : ℝ)*X 1 2) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (78337/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (78337/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (78337/100000 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (78337/100000 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((-1 : ℝ)*(X 0 0+X 2 0)) ∧ ((-1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 2+X 2 2)) ∧ ((1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((-1 : ℝ)*pair X 1 0) ∧ ((-1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 2) ∧ ((1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (78337/100000 : ℝ)*P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (78337/100000 : ℝ)*P 2 ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((1 : ℝ)*(X 0 1+X 1 1)) ∧ ((1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((1 : ℝ)*pair X 2 1) ∧ ((1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base7 : ((1 : ℝ)*T) ≤ (178281/100000 : ℝ) := by
    linarith only [f.Tcap]
  have base11 : ((1 : ℝ)*X 0 1+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    linarith only [(f.coord 0 1).2]
  have base33 : ((-1 : ℝ)*N 1+(-1 : ℝ)*N 2+(1 : ℝ)*P 0) ≤ (0 : ℝ) := by
    linarith only [f.Ptriangle 0,f.sum]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base49 : ((1 : ℝ)*X 0 0+(1 : ℝ)*X 2 0) ≤ (0 : ℝ) := by
    linarith only [order1.1]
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
  have s1_pow0 : (74003/100000 : ℝ) ^ (9/2 : ℝ) ≤ (6450033574062433581/25000000000000000000 : ℝ) := by
    have hpowers : (74003/100000 : ℝ)^9 ≤ (6450033574062433581/25000000000000000000 : ℝ)^2 := by
      have hnat : (74003 : ℕ)^9*25000000000000000000^2 ≤ 6450033574062433581^2*100000^9 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        74003 100000 6450033574062433581 25000000000000000000 9 2 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (74003/100000 : ℝ)) (X := (6450033574062433581/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 9 2 (by norm_num) hpowers
    exact h
  have s1_corner0a : (31450033574062433581/25000000000000000000 : ℝ) ≤ (10523285584940513/10000000000000000 : ℝ) ^ (9/2 : ℝ) := by
    have hpowers : (31450033574062433581/25000000000000000000 : ℝ)^2 ≤ (10523285584940513/10000000000000000 : ℝ)^9 := by
      have hnat : (31450033574062433581 : ℕ)^2*10000000000000000^9 ≤ 10523285584940513^9*25000000000000000000^2 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        31450033574062433581 25000000000000000000 10523285584940513 10000000000000000 2 9 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10523285584940513/10000000000000000 : ℝ)) (X := (31450033574062433581/25000000000000000000 : ℝ)) (by norm_num) 9 2 (by norm_num) hpowers
    exact h
  have s1_corner0b : (18950033574062433581/12500000000000000000 : ℝ) ≤ (5484354932601977/5000000000000000 : ℝ) ^ (9/2 : ℝ) := by
    have hpowers : (18950033574062433581/12500000000000000000 : ℝ)^2 ≤ (5484354932601977/5000000000000000 : ℝ)^9 := by
      have hnat : (18950033574062433581 : ℕ)^2*5000000000000000^9 ≤ 5484354932601977^9*12500000000000000000^2 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        18950033574062433581 12500000000000000000 5484354932601977 5000000000000000 2 9 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5484354932601977/5000000000000000 : ℝ)) (X := (18950033574062433581/12500000000000000000 : ℝ)) (by norm_num) 9 2 (by norm_num) hpowers
    exact h
  have major_s1_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(523285584940513/7400300000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(445424280263441/7400300000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (9/2 : ℝ)) (rho := (74003/100000 : ℝ)) (alpha := (523285584940513/7400300000000000 : ℝ)) (beta := (445424280263441/7400300000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow0,s1_corner0a]) (by linarith only [s1_pow0,s1_corner0b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![true, true, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (74003/100000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(523285584940513/7400300000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(445424280263441/7400300000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow1 : (1893/2500 : ℝ) ^ (9/2 : ℝ) ≤ (14302690079431899343/50000000000000000000 : ℝ) := by
    have hpowers : (1893/2500 : ℝ)^9 ≤ (14302690079431899343/50000000000000000000 : ℝ)^2 := by
      have hnat : (1893 : ℕ)^9*50000000000000000000^2 ≤ 14302690079431899343^2*2500^9 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1893 2500 14302690079431899343 50000000000000000000 9 2 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1893/2500 : ℝ)) (X := (14302690079431899343/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 9 2 (by norm_num) hpowers
    exact h
  have s1_corner1a : (64302690079431899343/50000000000000000000 : ℝ) ≤ (5287493088185759/5000000000000000 : ℝ) ^ (9/2 : ℝ) := by
    have hpowers : (64302690079431899343/50000000000000000000 : ℝ)^2 ≤ (5287493088185759/5000000000000000 : ℝ)^9 := by
      have hnat : (64302690079431899343 : ℕ)^2*5000000000000000^9 ≤ 5287493088185759^9*50000000000000000000^2 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        64302690079431899343 50000000000000000000 5287493088185759 5000000000000000 2 9 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5287493088185759/5000000000000000 : ℝ)) (X := (64302690079431899343/50000000000000000000 : ℝ)) (by norm_num) 9 2 (by norm_num) hpowers
    exact h
  have s1_corner1b : (39302690079431899343/25000000000000000000 : ℝ) ≤ (11057647118741791/10000000000000000 : ℝ) ^ (9/2 : ℝ) := by
    have hpowers : (39302690079431899343/25000000000000000000 : ℝ)^2 ≤ (11057647118741791/10000000000000000 : ℝ)^9 := by
      have hnat : (39302690079431899343 : ℕ)^2*10000000000000000^9 ≤ 11057647118741791^9*25000000000000000000^2 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        39302690079431899343 25000000000000000000 11057647118741791 10000000000000000 2 9 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11057647118741791/10000000000000000 : ℝ)) (X := (39302690079431899343/25000000000000000000 : ℝ)) (by norm_num) 9 2 (by norm_num) hpowers
    exact h
  have major_s1_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(95831029395253/1262000000000000 : ℝ)*((1 : ℝ)*(X 0 2+X 2 2))+(160886980790091/2524000000000000 : ℝ)*((-1 : ℝ)*(X 0 0+X 2 0)) := by
    have hh := chart_majorant (a := (9/2 : ℝ)) (rho := (1893/2500 : ℝ)) (alpha := (95831029395253/1262000000000000 : ℝ)) (beta := (160886980790091/2524000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow1,s1_corner1a]) (by linarith only [s1_pow1,s1_corner1b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![true, true, true]] hX 1 (by
        change ((1 : ℝ)*pair X 1 2) ≤ (1893/2500 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(95831029395253/1262000000000000 : ℝ)*((1 : ℝ)*pair X 1 2)+(160886980790091/2524000000000000 : ℝ)*((-1 : ℝ)*pair X 1 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow2 : (40709/50000 : ℝ) ^ (9/2 : ℝ) ≤ (39649885232787448011/100000000000000000000 : ℝ) := by
    have hpowers : (40709/50000 : ℝ)^9 ≤ (39649885232787448011/100000000000000000000 : ℝ)^2 := by
      have hnat : (40709 : ℕ)^9*100000000000000000000^2 ≤ 39649885232787448011^2*50000^9 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        40709 50000 39649885232787448011 100000000000000000000 9 2 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (40709/50000 : ℝ)) (X := (39649885232787448011/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 9 2 (by norm_num) hpowers
    exact h
  have s1_corner2a : (139649885232787448011/100000000000000000000 : ℝ) ≤ (5385192658161529/5000000000000000 : ℝ) ^ (9/2 : ℝ) := by
    have hpowers : (139649885232787448011/100000000000000000000 : ℝ)^2 ≤ (5385192658161529/5000000000000000 : ℝ)^9 := by
      have hnat : (139649885232787448011 : ℕ)^2*5000000000000000^9 ≤ 5385192658161529^9*100000000000000000000^2 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        139649885232787448011 100000000000000000000 5385192658161529 5000000000000000 2 9 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5385192658161529/5000000000000000 : ℝ)) (X := (139649885232787448011/100000000000000000000 : ℝ)) (by norm_num) 9 2 (by norm_num) hpowers
    exact h
  have s1_corner2b : (89649885232787448011/50000000000000000000 : ℝ) ≤ (11385472323112959/10000000000000000 : ℝ) ^ (9/2 : ℝ) := by
    have hpowers : (89649885232787448011/50000000000000000000 : ℝ)^2 ≤ (11385472323112959/10000000000000000 : ℝ)^9 := by
      have hnat : (89649885232787448011 : ℕ)^2*10000000000000000^9 ≤ 11385472323112959^9*50000000000000000000^2 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        89649885232787448011 50000000000000000000 11385472323112959 10000000000000000 2 9 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11385472323112959/10000000000000000 : ℝ)) (X := (89649885232787448011/50000000000000000000 : ℝ)) (by norm_num) 9 2 (by norm_num) hpowers
    exact h
  have major_s1_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(385192658161529/4070900000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(615087006789901/8141800000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (9/2 : ℝ)) (rho := (40709/50000 : ℝ)) (alpha := (385192658161529/4070900000000000 : ℝ)) (beta := (615087006789901/8141800000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow2,s1_corner2a]) (by linarith only [s1_pow2,s1_corner2b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![true, true, true]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (40709/50000 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(385192658161529/4070900000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(615087006789901/8141800000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s1_0 : ((-52991521/250000000 : ℝ)*X 0 0+(307737923/625000000 : ℝ)*X 0 1+(1361716377/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c312083_s1_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_2 : ((3553257591/10000000000 : ℝ)*X 2 0+(6625129989/10000000000 : ℝ)*X 2 1+(-1101249983/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c312083_s1_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_6 : ((3041013903/10000000000 : ℝ)*X 0 0+(462488133/1000000000 : ℝ)*X 0 1+(19932107/40000000 : ℝ)*X 0 2+(3041013903/10000000000 : ℝ)*X 1 0+(462488133/1000000000 : ℝ)*X 1 1+(19932107/40000000 : ℝ)*X 1 2+(3041013903/10000000000 : ℝ)*X 2 0+(462488133/1000000000 : ℝ)*X 2 1+(19932107/40000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c312083_s1_s1_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_7 : ((-48324121/200000000 : ℝ)*X 0 0+(4542668467/10000000000 : ℝ)*X 0 1+(2790468147/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c312083_s1_s1_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_8 : ((1543466159/2500000000 : ℝ)*X 1 0+(415621/2000000000 : ℝ)*X 1 1+(2730261101/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c312083_s1_s1_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_9 : ((2521354659/10000000000 : ℝ)*X 2 0+(3921555369/5000000000 : ℝ)*X 2 1+(-200767313/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c312083_s1_s1_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_13 : ((94788383/312500000 : ℝ)*X 0 0+(5035012737/10000000000 : ℝ)*X 0 1+(2289285717/5000000000 : ℝ)*X 0 2+(94788383/312500000 : ℝ)*X 1 0+(5035012737/10000000000 : ℝ)*X 1 1+(2289285717/5000000000 : ℝ)*X 1 2+(94788383/312500000 : ℝ)*X 2 0+(5035012737/10000000000 : ℝ)*X 2 1+(2289285717/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c312083_s1_s1_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_14 : ((-934240047/10000000000 : ℝ)*X 0 0+(132537099/400000000 : ℝ)*X 0 1+(3822400921/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c312083_s1_s1_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_15 : ((529380823/625000000 : ℝ)*X 1 0+(-47034373/5000000000 : ℝ)*X 1 1+(2723259637/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c312083_s1_s1_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_16 : ((3799899269/10000000000 : ℝ)*X 2 0+(1422543017/2000000000 : ℝ)*X 2 1+(-1168922361/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c312083_s1_s1_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_20 : ((501534229/2000000000 : ℝ)*X 0 0+(3541021249/10000000000 : ℝ)*X 0 1+(3203066311/5000000000 : ℝ)*X 0 2+(501534229/2000000000 : ℝ)*X 1 0+(3541021249/10000000000 : ℝ)*X 1 1+(3203066311/5000000000 : ℝ)*X 1 2+(501534229/2000000000 : ℝ)*X 2 0+(3541021249/10000000000 : ℝ)*X 2 1+(3203066311/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c312083_s1_s1_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_21 : ((-204682421/1250000000 : ℝ)*X 0 0+(5790150401/10000000000 : ℝ)*X 0 1+(2467647459/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c312083_s1_s1_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_22 : ((1944239223/2500000000 : ℝ)*X 1 0+(231799/2500000000 : ℝ)*X 1 1+(114137113/312500000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c312083_s1_s1_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_23 : ((1582512513/5000000000 : ℝ)*X 2 0+(6919039127/10000000000 : ℝ)*X 2 1+(-1118301201/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c312083_s1_s1_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_27 : ((4507228737/10000000000 : ℝ)*X 0 0+(106600911/250000000 : ℝ)*X 0 1+(39460377/100000000 : ℝ)*X 0 2+(4507228737/10000000000 : ℝ)*X 1 0+(106600911/250000000 : ℝ)*X 1 1+(39460377/100000000 : ℝ)*X 1 2+(4507228737/10000000000 : ℝ)*X 2 0+(106600911/250000000 : ℝ)*X 2 1+(39460377/100000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c312083_s1_s1_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s1_0 : (0 : ℝ) ≤ ((47343/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(47343/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (60519510204729547430279630277/4752357770342500000000000000000000 : ℝ) := by norm_num
    linear_combination (11690493257/25000000000 : ℝ)*(base7) + (130167450269/200000000000 : ℝ)*(base49) + (300624776037/1000000000000 : ℝ)*(base60) + (29802704543/10000000000 : ℝ)*(major_s1_0) + (29802704543/10000000000 : ℝ)*(major_s1_1) + (29802704543/10000000000 : ℝ)*(major_s1_2) + (1465579/6250000000 : ℝ)*(sp_s1_0) + (145924373/1000000000000 : ℝ)*(sp_s1_6) + (1948440828361/500000000000 : ℝ)*(sp_s1_7) + (243569344447/62500000000 : ℝ)*(sp_s1_8) + (487140127177/125000000000 : ℝ)*(sp_s1_9) + (281624634387/125000000000 : ℝ)*(sp_s1_13) + (2434027/500000000000 : ℝ)*(sp_s1_14) + (1438283/125000000000 : ℝ)*(sp_s1_22) + (446380817297/250000000000 : ℝ)*(f.failure) + (487140127177/125000000000 : ℝ)*(f.sum) + (18564944653124451/1027495160000000000000000000000 : ℝ)*base63 + (404250770860659/407090000000000000000000000 : ℝ)*base64 + (4879265346361/12620000000000000000000000 : ℝ)*base66 + (1616370468439/16283600000000000000000000 : ℝ)*base69 + (24185573272892612387/30125881270000000000000000000000 : ℝ)*base70 + (92674770702399/185007500000000000000000000 : ℝ)*base72 + (14574341807849/25240000000000000000000000 : ℝ)*base74 + (3388186846187/9250375000000000000000000 : ℝ)*base76 + (430112187292721303/933917860000000000000000000000 : ℝ)*base78 + (5839/25000000000000000 : ℝ)*base86 + (5839/25000000000000000 : ℝ)*base88 + (5839/25000000000000000 : ℝ)*base90 + (1/1000000000000 : ℝ)*base93 + hcertificate_margin
  have ratio_s1_1 : (0 : ℝ) ≤ ((20729/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(20729/50000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (17973601444348577472923878768551/1900943108137000000000000000000000000 : ℝ) := by norm_num
    linear_combination (80103/6250000000 : ℝ)*(base33) + (778459727507/1000000000000 : ℝ)*(base40) + (669707543553/1000000000000 : ℝ)*(base49) + (319653987171/500000000000 : ℝ)*(base60) + (2639814605477/1000000000000 : ℝ)*(major_s1_0) + (2639827421957/1000000000000 : ℝ)*(major_s1_1) + (2639827421957/1000000000000 : ℝ)*(major_s1_2) + (441237/40000000000 : ℝ)*(sp_s1_2) + (3698092783099/1000000000000 : ℝ)*(sp_s1_14) + (3697985865561/1000000000000 : ℝ)*(sp_s1_15) + (3698068935693/1000000000000 : ℝ)*(sp_s1_16) + (790776749637/500000000000 : ℝ)*(sp_s1_20) + (94101057/1000000000000 : ℝ)*(sp_s1_22) + (5409833/1000000000000 : ℝ)*(sp_s1_27) + (790779454553/500000000000 : ℝ)*(f.failure) + (3698092783099/1000000000000 : ℝ)*(f.sum) + (24196791540976024763/102749516000000000000000000000000 : ℝ)*base62 + (1573078943763477/8141800000000000000000000000 : ℝ)*base65 + (574116453643079/1262000000000000000000000000 : ℝ)*base66 + (180398371865617/4070900000000000000000000000 : ℝ)*base68 + (193900153396030516309/602517625400000000000000000000000 : ℝ)*base71 + (456681408073553/7400300000000000000000000000 : ℝ)*base72 + (1354250631438713/2524000000000000000000000000 : ℝ)*base75 + (2081912826955421/7400300000000000000000000000 : ℝ)*base77 + (34145257471517083297/93391786000000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base82 + (1/1000000000000 : ℝ)*base84 + (45111/50000000000000000 : ℝ)*base86 + (45111/50000000000000000 : ℝ)*base88 + (45111/50000000000000000 : ℝ)*base90 + (1/1000000000000 : ℝ)*base93 + hcertificate_margin
  have ratio_s1_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(3251/6250 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(3251/6250 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (21932713021115635589470652565297/3801886216274000000000000000000000000 : ℝ) := by norm_num
    linear_combination (103092162467/250000000000 : ℝ)*(base7) + (376793/200000000000 : ℝ)*(base11) + (29527158597/50000000000 : ℝ)*(base40) + (736959792931/1000000000000 : ℝ)*(base49) + (61669/500000000000 : ℝ)*(base60) + (3793162171533/1000000000000 : ℝ)*(major_s1_0) + (3793162171533/1000000000000 : ℝ)*(major_s1_1) + (3793162171533/1000000000000 : ℝ)*(major_s1_2) + (17334087/1000000000000 : ℝ)*(sp_s1_2) + (20381207/1000000000000 : ℝ)*(sp_s1_16) + (5068723727541/1000000000000 : ℝ)*(sp_s1_21) + (2534362805753/500000000000 : ℝ)*(sp_s1_22) + (5068687896211/1000000000000 : ℝ)*(sp_s1_23) + (2684907140899/1000000000000 : ℝ)*(sp_s1_27) + (227253849103/100000000000 : ℝ)*(f.failure) + (2534362805753/500000000000 : ℝ)*(f.sum) + (86352686566010022947/102749516000000000000000000000000 : ℝ)*base62 + (2021089221355947/8141800000000000000000000000 : ℝ)*base64 + (154789170042751/1262000000000000000000000000 : ℝ)*base66 + (2922430925103393/4070900000000000000000000000 : ℝ)*base68 + (174885545768843146419/602517625400000000000000000000000 : ℝ)*base70 + (761283171725173/7400300000000000000000000000 : ℝ)*base73 + (757060695487103/2524000000000000000000000000 : ℝ)*base74 + (695365372783421/7400300000000000000000000000 : ℝ)*base76 + (5672887667105966007/93391786000000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base84 + (961/10000000000000000 : ℝ)*base86 + (961/10000000000000000 : ℝ)*base88 + (961/10000000000000000 : ℝ)*base90 + (1/1000000000000 : ℝ)*base93 + hcertificate_margin
  exact ⟨ratio_s1_0,ratio_s1_1,ratio_s1_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (166913/100000 : ℝ) (178281/100000 : ℝ) (78337/100000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![true, true, true]])
    (hprev0 : (0 : ℝ) ≤ ((74003/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(74003/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1893/2500 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(1893/2500 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(40709/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(40709/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((47343/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(47343/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((20729/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(20729/50000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(3251/6250 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(3251/6250 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c312083_s1 p hpa hpb X hX hprev0

#print axioms solution

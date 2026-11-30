-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c308062_s2
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T21:38:52.654663+00:00
-- url     : https://prove2.me/submissions/d39eae4c-33aa-4491-909c-76fd7c49b61d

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
theorem collision_support_c308062_s2_s2_0 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-33790213/250000000 : ℝ)*x 0 + (4994502163/10000000000 : ℝ)*x 1 + (-60613929/100000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (33790213/250000000 : ℝ)^69 ≤ (7386969281547/100000000000000 : ℝ)^53 := by
    have hnat : (33790213 : ℕ)^69*100000000000000^53 ≤ 7386969281547^53*250000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      33790213 250000000 7386969281547 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4994502163/10000000000 : ℝ)^69 ≤ (40501488499703/100000000000000 : ℝ)^53 := by
    have hnat : (4994502163 : ℕ)^69*100000000000000^53 ≤ 40501488499703^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4994502163 10000000000 40501488499703 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (60613929/100000000 : ℝ)^69 ≤ (52111542207087/100000000000000 : ℝ)^53 := by
    have hnat : (60613929 : ℕ)^69*100000000000000^53 ≤ 52111542207087^53*100000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      60613929 100000000 52111542207087 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-33790213/250000000 : ℝ), (4994502163/10000000000 : ℝ), (-60613929/100000000 : ℝ)] ![(7386969281547/100000000000000 : ℝ), (40501488499703/100000000000000 : ℝ), (52111542207087/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-33790213/250000000 : ℝ)|^69 ≤ (7386969281547/100000000000000 : ℝ)^53
        have hw : |(-33790213/250000000 : ℝ)|=(33790213/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4994502163/10000000000 : ℝ)|^69 ≤ (40501488499703/100000000000000 : ℝ)^53
        have hw : |(4994502163/10000000000 : ℝ)|=(4994502163/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-60613929/100000000 : ℝ)|^69 ≤ (52111542207087/100000000000000 : ℝ)^53
        have hw : |(-60613929/100000000 : ℝ)|=(60613929/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308062_s2_s2_1 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (20092461/40000000 : ℝ)*x 0 + (-685823859/5000000000 : ℝ)*x 1 + (-376348373/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (20092461/40000000 : ℝ)^69 ≤ (40803825713831/100000000000000 : ℝ)^53 := by
    have hnat : (20092461 : ℕ)^69*100000000000000^53 ≤ 40803825713831^53*40000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      20092461 40000000 40803825713831 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (685823859/5000000000 : ℝ)^69 ≤ (7529870664931/100000000000000 : ℝ)^53 := by
    have hnat : (685823859 : ℕ)^69*100000000000000^53 ≤ 7529870664931^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      685823859 5000000000 7529870664931 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (376348373/625000000 : ℝ)^69 ≤ (6458287951591/12500000000000 : ℝ)^53 := by
    have hnat : (376348373 : ℕ)^69*12500000000000^53 ≤ 6458287951591^53*625000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      376348373 625000000 6458287951591 12500000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(20092461/40000000 : ℝ), (-685823859/5000000000 : ℝ), (-376348373/625000000 : ℝ)] ![(40803825713831/100000000000000 : ℝ), (7529870664931/100000000000000 : ℝ), (6458287951591/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(20092461/40000000 : ℝ)|^69 ≤ (40803825713831/100000000000000 : ℝ)^53
        have hw : |(20092461/40000000 : ℝ)|=(20092461/40000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-685823859/5000000000 : ℝ)|^69 ≤ (7529870664931/100000000000000 : ℝ)^53
        have hw : |(-685823859/5000000000 : ℝ)|=(685823859/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-376348373/625000000 : ℝ)|^69 ≤ (6458287951591/12500000000000 : ℝ)^53
        have hw : |(-376348373/625000000 : ℝ)|=(376348373/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308062_s2_s2_2 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5363160301/10000000000 : ℝ)*x 0 + (5396864019/10000000000 : ℝ)*x 1 + (225604157/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5363160301/10000000000 : ℝ)^69 ≤ (44436156172563/100000000000000 : ℝ)^53 := by
    have hnat : (5363160301 : ℕ)^69*100000000000000^53 ≤ 44436156172563^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5363160301 10000000000 44436156172563 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5396864019/10000000000 : ℝ)^69 ≤ (22400026347341/50000000000000 : ℝ)^53 := by
    have hnat : (5396864019 : ℕ)^69*50000000000000^53 ≤ 22400026347341^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5396864019 10000000000 22400026347341 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (225604157/1250000000 : ℝ)^69 ≤ (10763791117529/100000000000000 : ℝ)^53 := by
    have hnat : (225604157 : ℕ)^69*100000000000000^53 ≤ 10763791117529^53*1250000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      225604157 1250000000 10763791117529 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5363160301/10000000000 : ℝ), (5396864019/10000000000 : ℝ), (225604157/1250000000 : ℝ)] ![(44436156172563/100000000000000 : ℝ), (22400026347341/50000000000000 : ℝ), (10763791117529/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5363160301/10000000000 : ℝ)|^69 ≤ (44436156172563/100000000000000 : ℝ)^53
        have hw : |(5363160301/10000000000 : ℝ)|=(5363160301/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5396864019/10000000000 : ℝ)|^69 ≤ (22400026347341/50000000000000 : ℝ)^53
        have hw : |(5396864019/10000000000 : ℝ)|=(5396864019/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(225604157/1250000000 : ℝ)|^69 ≤ (10763791117529/100000000000000 : ℝ)^53
        have hw : |(225604157/1250000000 : ℝ)|=(225604157/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308062_s2_s2_7 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-1470287667/10000000000 : ℝ)*x 0 + (101307169/312500000 : ℝ)*x 1 + (-7493577561/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1470287667/10000000000 : ℝ)^69 ≤ (515148081679/6250000000000 : ℝ)^53 := by
    have hnat : (1470287667 : ℕ)^69*6250000000000^53 ≤ 515148081679^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1470287667 10000000000 515148081679 6250000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (101307169/312500000 : ℝ)^69 ≤ (5768251346497/25000000000000 : ℝ)^53 := by
    have hnat : (101307169 : ℕ)^69*25000000000000^53 ≤ 5768251346497^53*312500000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      101307169 312500000 5768251346497 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (7493577561/10000000000 : ℝ)^69 ≤ (2146394540501/3125000000000 : ℝ)^53 := by
    have hnat : (7493577561 : ℕ)^69*3125000000000^53 ≤ 2146394540501^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7493577561 10000000000 2146394540501 3125000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1470287667/10000000000 : ℝ), (101307169/312500000 : ℝ), (-7493577561/10000000000 : ℝ)] ![(515148081679/6250000000000 : ℝ), (5768251346497/25000000000000 : ℝ), (2146394540501/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1470287667/10000000000 : ℝ)|^69 ≤ (515148081679/6250000000000 : ℝ)^53
        have hw : |(-1470287667/10000000000 : ℝ)|=(1470287667/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(101307169/312500000 : ℝ)|^69 ≤ (5768251346497/25000000000000 : ℝ)^53
        have hw : |(101307169/312500000 : ℝ)|=(101307169/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-7493577561/10000000000 : ℝ)|^69 ≤ (2146394540501/3125000000000 : ℝ)^53
        have hw : |(-7493577561/10000000000 : ℝ)|=(7493577561/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308062_s2_s2_8 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3651778841/10000000000 : ℝ)*x 0 + (-228527789/2500000000 : ℝ)*x 1 + (-7488029153/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3651778841/10000000000 : ℝ)^69 ≤ (26942031838749/100000000000000 : ℝ)^53 := by
    have hnat : (3651778841 : ℕ)^69*100000000000000^53 ≤ 26942031838749^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3651778841 10000000000 26942031838749 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (228527789/2500000000 : ℝ)^69 ≤ (1109885918519/25000000000000 : ℝ)^53 := by
    have hnat : (228527789 : ℕ)^69*25000000000000^53 ≤ 1109885918519^53*2500000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      228527789 2500000000 1109885918519 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (7488029153/10000000000 : ℝ)^69 ≤ (13723684894613/20000000000000 : ℝ)^53 := by
    have hnat : (7488029153 : ℕ)^69*20000000000000^53 ≤ 13723684894613^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7488029153 10000000000 13723684894613 20000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3651778841/10000000000 : ℝ), (-228527789/2500000000 : ℝ), (-7488029153/10000000000 : ℝ)] ![(26942031838749/100000000000000 : ℝ), (1109885918519/25000000000000 : ℝ), (13723684894613/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3651778841/10000000000 : ℝ)|^69 ≤ (26942031838749/100000000000000 : ℝ)^53
        have hw : |(3651778841/10000000000 : ℝ)|=(3651778841/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-228527789/2500000000 : ℝ)|^69 ≤ (1109885918519/25000000000000 : ℝ)^53
        have hw : |(-228527789/2500000000 : ℝ)|=(228527789/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-7488029153/10000000000 : ℝ)|^69 ≤ (13723684894613/20000000000000 : ℝ)^53
        have hw : |(-7488029153/10000000000 : ℝ)|=(7488029153/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308062_s2_s2_9 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (38775501/100000000 : ℝ)*x 0 + (350145397/500000000 : ℝ)*x 1 + (717181369/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (38775501/100000000 : ℝ)^69 ≤ (14565263329423/50000000000000 : ℝ)^53 := by
    have hnat : (38775501 : ℕ)^69*50000000000000^53 ≤ 14565263329423^53*100000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      38775501 100000000 14565263329423 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (350145397/500000000 : ℝ)^69 ≤ (1257766462753/2000000000000 : ℝ)^53 := by
    have hnat : (350145397 : ℕ)^69*2000000000000^53 ≤ 1257766462753^53*500000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      350145397 500000000 1257766462753 2000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (717181369/5000000000 : ℝ)^69 ≤ (7981150190129/100000000000000 : ℝ)^53 := by
    have hnat : (717181369 : ℕ)^69*100000000000000^53 ≤ 7981150190129^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      717181369 5000000000 7981150190129 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(38775501/100000000 : ℝ), (350145397/500000000 : ℝ), (717181369/5000000000 : ℝ)] ![(14565263329423/50000000000000 : ℝ), (1257766462753/2000000000000 : ℝ), (7981150190129/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(38775501/100000000 : ℝ)|^69 ≤ (14565263329423/50000000000000 : ℝ)^53
        have hw : |(38775501/100000000 : ℝ)|=(38775501/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(350145397/500000000 : ℝ)|^69 ≤ (1257766462753/2000000000000 : ℝ)^53
        have hw : |(350145397/500000000 : ℝ)|=(350145397/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(717181369/5000000000 : ℝ)|^69 ≤ (7981150190129/100000000000000 : ℝ)^53
        have hw : |(717181369/5000000000 : ℝ)|=(717181369/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308062_s2_s2_13 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4273514957/10000000000 : ℝ)*x 0 + (7346116663/10000000000 : ℝ)*x 1 + (-1804307/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4273514957/10000000000 : ℝ)^69 ≤ (33061622680481/100000000000000 : ℝ)^53 := by
    have hnat : (4273514957 : ℕ)^69*100000000000000^53 ≤ 33061622680481^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4273514957 10000000000 33061622680481 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (7346116663/10000000000 : ℝ)^69 ≤ (66930249858449/100000000000000 : ℝ)^53 := by
    have hnat : (7346116663 : ℕ)^69*100000000000000^53 ≤ 66930249858449^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7346116663 10000000000 66930249858449 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1804307/2500000000 : ℝ)^69 ≤ (812744333/10000000000000 : ℝ)^53 := by
    have hnat : (1804307 : ℕ)^69*10000000000000^53 ≤ 812744333^53*2500000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1804307 2500000000 812744333 10000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4273514957/10000000000 : ℝ), (7346116663/10000000000 : ℝ), (-1804307/2500000000 : ℝ)] ![(33061622680481/100000000000000 : ℝ), (66930249858449/100000000000000 : ℝ), (812744333/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4273514957/10000000000 : ℝ)|^69 ≤ (33061622680481/100000000000000 : ℝ)^53
        have hw : |(4273514957/10000000000 : ℝ)|=(4273514957/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(7346116663/10000000000 : ℝ)|^69 ≤ (66930249858449/100000000000000 : ℝ)^53
        have hw : |(7346116663/10000000000 : ℝ)|=(7346116663/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1804307/2500000000 : ℝ)|^69 ≤ (812744333/10000000000000 : ℝ)^53
        have hw : |(-1804307/2500000000 : ℝ)|=(1804307/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308062_s2_s2_14 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-17984459/200000000 : ℝ)*x 0 + (3605603327/10000000000 : ℝ)*x 1 + (-753296459/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (17984459/200000000 : ℝ)^69 ≤ (21728200813/500000000000 : ℝ)^53 := by
    have hnat : (17984459 : ℕ)^69*500000000000^53 ≤ 21728200813^53*200000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      17984459 200000000 21728200813 500000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3605603327/10000000000 : ℝ)^69 ≤ (13249681637783/50000000000000 : ℝ)^53 := by
    have hnat : (3605603327 : ℕ)^69*50000000000000^53 ≤ 13249681637783^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3605603327 10000000000 13249681637783 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (753296459/1000000000 : ℝ)^69 ≤ (4322187284321/6250000000000 : ℝ)^53 := by
    have hnat : (753296459 : ℕ)^69*6250000000000^53 ≤ 4322187284321^53*1000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      753296459 1000000000 4322187284321 6250000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-17984459/200000000 : ℝ), (3605603327/10000000000 : ℝ), (-753296459/1000000000 : ℝ)] ![(21728200813/500000000000 : ℝ), (13249681637783/50000000000000 : ℝ), (4322187284321/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-17984459/200000000 : ℝ)|^69 ≤ (21728200813/500000000000 : ℝ)^53
        have hw : |(-17984459/200000000 : ℝ)|=(17984459/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3605603327/10000000000 : ℝ)|^69 ≤ (13249681637783/50000000000000 : ℝ)^53
        have hw : |(3605603327/10000000000 : ℝ)|=(3605603327/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-753296459/1000000000 : ℝ)|^69 ≤ (4322187284321/6250000000000 : ℝ)^53
        have hw : |(-753296459/1000000000 : ℝ)|=(753296459/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308062_s2_s2_15 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4999657/15625000 : ℝ)*x 0 + (-1468253327/10000000000 : ℝ)*x 1 + (-3763692789/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4999657/15625000 : ℝ)^69 ≤ (907365987859/4000000000000 : ℝ)^53 := by
    have hnat : (4999657 : ℕ)^69*4000000000000^53 ≤ 907365987859^53*15625000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4999657 15625000 907365987859 4000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1468253327/10000000000 : ℝ)^69 ≤ (1028440642731/12500000000000 : ℝ)^53 := by
    have hnat : (1468253327 : ℕ)^69*12500000000000^53 ≤ 1028440642731^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1468253327 10000000000 1028440642731 12500000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3763692789/5000000000 : ℝ)^69 ≤ (55270660117/80000000000 : ℝ)^53 := by
    have hnat : (3763692789 : ℕ)^69*80000000000^53 ≤ 55270660117^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3763692789 5000000000 55270660117 80000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4999657/15625000 : ℝ), (-1468253327/10000000000 : ℝ), (-3763692789/5000000000 : ℝ)] ![(907365987859/4000000000000 : ℝ), (1028440642731/12500000000000 : ℝ), (55270660117/80000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4999657/15625000 : ℝ)|^69 ≤ (907365987859/4000000000000 : ℝ)^53
        have hw : |(4999657/15625000 : ℝ)|=(4999657/15625000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1468253327/10000000000 : ℝ)|^69 ≤ (1028440642731/12500000000000 : ℝ)^53
        have hw : |(-1468253327/10000000000 : ℝ)|=(1468253327/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-3763692789/5000000000 : ℝ)|^69 ≤ (55270660117/80000000000 : ℝ)^53
        have hw : |(-3763692789/5000000000 : ℝ)|=(3763692789/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308062_s2_s2_16 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3417425091/5000000000 : ℝ)*x 0 + (406904183/1000000000 : ℝ)*x 1 + (57765951/400000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3417425091/5000000000 : ℝ)^69 ≤ (12186131571121/20000000000000 : ℝ)^53 := by
    have hnat : (3417425091 : ℕ)^69*20000000000000^53 ≤ 12186131571121^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3417425091 5000000000 12186131571121 20000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (406904183/1000000000 : ℝ)^69 ≤ (1938576799459/6250000000000 : ℝ)^53 := by
    have hnat : (406904183 : ℕ)^69*6250000000000^53 ≤ 1938576799459^53*1000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      406904183 1000000000 1938576799459 6250000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (57765951/400000000 : ℝ)^69 ≤ (2013028334487/25000000000000 : ℝ)^53 := by
    have hnat : (57765951 : ℕ)^69*25000000000000^53 ≤ 2013028334487^53*400000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      57765951 400000000 2013028334487 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3417425091/5000000000 : ℝ), (406904183/1000000000 : ℝ), (57765951/400000000 : ℝ)] ![(12186131571121/20000000000000 : ℝ), (1938576799459/6250000000000 : ℝ), (2013028334487/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3417425091/5000000000 : ℝ)|^69 ≤ (12186131571121/20000000000000 : ℝ)^53
        have hw : |(3417425091/5000000000 : ℝ)|=(3417425091/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(406904183/1000000000 : ℝ)|^69 ≤ (1938576799459/6250000000000 : ℝ)^53
        have hw : |(406904183/1000000000 : ℝ)|=(406904183/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(57765951/400000000 : ℝ)|^69 ≤ (2013028334487/25000000000000 : ℝ)^53
        have hw : |(57765951/400000000 : ℝ)|=(57765951/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308062_s2_s2_20 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (7648597231/10000000000 : ℝ)*x 0 + (1954976053/5000000000 : ℝ)*x 1 + (-9714647/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (7648597231/10000000000 : ℝ)^69 ≤ (705401976991/1000000000000 : ℝ)^53 := by
    have hnat : (7648597231 : ℕ)^69*1000000000000^53 ≤ 705401976991^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7648597231 10000000000 705401976991 1000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1954976053/5000000000 : ℝ)^69 ≤ (14723917840619/50000000000000 : ℝ)^53 := by
    have hnat : (1954976053 : ℕ)^69*50000000000000^53 ≤ 14723917840619^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1954976053 5000000000 14723917840619 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (9714647/10000000000 : ℝ)^69 ≤ (11966607089/100000000000000 : ℝ)^53 := by
    have hnat : (9714647 : ℕ)^69*100000000000000^53 ≤ 11966607089^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      9714647 10000000000 11966607089 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(7648597231/10000000000 : ℝ), (1954976053/5000000000 : ℝ), (-9714647/10000000000 : ℝ)] ![(705401976991/1000000000000 : ℝ), (14723917840619/50000000000000 : ℝ), (11966607089/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(7648597231/10000000000 : ℝ)|^69 ≤ (705401976991/1000000000000 : ℝ)^53
        have hw : |(7648597231/10000000000 : ℝ)|=(7648597231/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1954976053/5000000000 : ℝ)|^69 ≤ (14723917840619/50000000000000 : ℝ)^53
        have hw : |(1954976053/5000000000 : ℝ)|=(1954976053/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-9714647/10000000000 : ℝ)|^69 ≤ (11966607089/100000000000000 : ℝ)^53
        have hw : |(-9714647/10000000000 : ℝ)|=(9714647/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308062_s2_s2_21 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-141966497/5000000000 : ℝ)*x 0 + (6273763147/10000000000 : ℝ)*x 1 + (-5371870149/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (141966497/5000000000 : ℝ)^69 ≤ (968862529357/100000000000000 : ℝ)^53 := by
    have hnat : (141966497 : ℕ)^69*100000000000000^53 ≤ 968862529357^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      141966497 5000000000 968862529357 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6273763147/10000000000 : ℝ)^69 ≤ (27250503832833/50000000000000 : ℝ)^53 := by
    have hnat : (6273763147 : ℕ)^69*50000000000000^53 ≤ 27250503832833^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6273763147 10000000000 27250503832833 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5371870149/10000000000 : ℝ)^69 ≤ (11132532445653/25000000000000 : ℝ)^53 := by
    have hnat : (5371870149 : ℕ)^69*25000000000000^53 ≤ 11132532445653^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5371870149 10000000000 11132532445653 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-141966497/5000000000 : ℝ), (6273763147/10000000000 : ℝ), (-5371870149/10000000000 : ℝ)] ![(968862529357/100000000000000 : ℝ), (27250503832833/50000000000000 : ℝ), (11132532445653/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-141966497/5000000000 : ℝ)|^69 ≤ (968862529357/100000000000000 : ℝ)^53
        have hw : |(-141966497/5000000000 : ℝ)|=(141966497/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(6273763147/10000000000 : ℝ)|^69 ≤ (27250503832833/50000000000000 : ℝ)^53
        have hw : |(6273763147/10000000000 : ℝ)|=(6273763147/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-5371870149/10000000000 : ℝ)|^69 ≤ (11132532445653/25000000000000 : ℝ)^53
        have hw : |(-5371870149/10000000000 : ℝ)|=(5371870149/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308062_s2_s2_22 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1640529473/2500000000 : ℝ)*x 0 + (-112615871/2000000000 : ℝ)*x 1 + (-2466473631/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1640529473/2500000000 : ℝ)^69 ≤ (14446147529241/25000000000000 : ℝ)^53 := by
    have hnat : (1640529473 : ℕ)^69*25000000000000^53 ≤ 14446147529241^53*2500000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1640529473 2500000000 14446147529241 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (112615871/2000000000 : ℝ)^69 ≤ (1181280607147/50000000000000 : ℝ)^53 := by
    have hnat : (112615871 : ℕ)^69*50000000000000^53 ≤ 1181280607147^53*2000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      112615871 2000000000 1181280607147 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2466473631/5000000000 : ℝ)^69 ≤ (19926424322053/50000000000000 : ℝ)^53 := by
    have hnat : (2466473631 : ℕ)^69*50000000000000^53 ≤ 19926424322053^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2466473631 5000000000 19926424322053 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1640529473/2500000000 : ℝ), (-112615871/2000000000 : ℝ), (-2466473631/5000000000 : ℝ)] ![(14446147529241/25000000000000 : ℝ), (1181280607147/50000000000000 : ℝ), (19926424322053/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1640529473/2500000000 : ℝ)|^69 ≤ (14446147529241/25000000000000 : ℝ)^53
        have hw : |(1640529473/2500000000 : ℝ)|=(1640529473/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-112615871/2000000000 : ℝ)|^69 ≤ (1181280607147/50000000000000 : ℝ)^53
        have hw : |(-112615871/2000000000 : ℝ)|=(112615871/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2466473631/5000000000 : ℝ)|^69 ≤ (19926424322053/50000000000000 : ℝ)^53
        have hw : |(-2466473631/5000000000 : ℝ)|=(2466473631/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308062_s2_s2_23 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1955426739/5000000000 : ℝ)*x 0 + (6705875313/10000000000 : ℝ)*x 1 + (14442601/78125000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1955426739/5000000000 : ℝ)^69 ≤ (14728337047603/50000000000000 : ℝ)^53 := by
    have hnat : (1955426739 : ℕ)^69*50000000000000^53 ≤ 14728337047603^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1955426739 5000000000 14728337047603 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6705875313/10000000000 : ℝ)^69 ≤ (2377522661119/4000000000000 : ℝ)^53 := by
    have hnat : (6705875313 : ℕ)^69*4000000000000^53 ≤ 2377522661119^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6705875313 10000000000 2377522661119 4000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (14442601/78125000 : ℝ)^69 ≤ (277631484207/2500000000000 : ℝ)^53 := by
    have hnat : (14442601 : ℕ)^69*2500000000000^53 ≤ 277631484207^53*78125000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      14442601 78125000 277631484207 2500000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1955426739/5000000000 : ℝ), (6705875313/10000000000 : ℝ), (14442601/78125000 : ℝ)] ![(14728337047603/50000000000000 : ℝ), (2377522661119/4000000000000 : ℝ), (277631484207/2500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1955426739/5000000000 : ℝ)|^69 ≤ (14728337047603/50000000000000 : ℝ)^53
        have hw : |(1955426739/5000000000 : ℝ)|=(1955426739/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(6705875313/10000000000 : ℝ)|^69 ≤ (2377522661119/4000000000000 : ℝ)^53
        have hw : |(6705875313/10000000000 : ℝ)|=(6705875313/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(14442601/78125000 : ℝ)|^69 ≤ (277631484207/2500000000000 : ℝ)^53
        have hw : |(14442601/78125000 : ℝ)|=(14442601/78125000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308062_s2_s2_27 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (8139194267/10000000000 : ℝ)*x 0 + (3250885291/10000000000 : ℝ)*x 1 + (-26326191/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (8139194267/10000000000 : ℝ)^69 ≤ (76486911444609/100000000000000 : ℝ)^53 := by
    have hnat : (8139194267 : ℕ)^69*100000000000000^53 ≤ 76486911444609^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      8139194267 10000000000 76486911444609 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3250885291/10000000000 : ℝ)^69 ≤ (2894618947189/12500000000000 : ℝ)^53 := by
    have hnat : (3250885291 : ℕ)^69*12500000000000^53 ≤ 2894618947189^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3250885291 10000000000 2894618947189 12500000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (26326191/2000000000 : ℝ)^69 ≤ (178068485547/50000000000000 : ℝ)^53 := by
    have hnat : (26326191 : ℕ)^69*50000000000000^53 ≤ 178068485547^53*2000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      26326191 2000000000 178068485547 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(8139194267/10000000000 : ℝ), (3250885291/10000000000 : ℝ), (-26326191/2000000000 : ℝ)] ![(76486911444609/100000000000000 : ℝ), (2894618947189/12500000000000 : ℝ), (178068485547/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(8139194267/10000000000 : ℝ)|^69 ≤ (76486911444609/100000000000000 : ℝ)^53
        have hw : |(8139194267/10000000000 : ℝ)|=(8139194267/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3250885291/10000000000 : ℝ)|^69 ≤ (2894618947189/12500000000000 : ℝ)^53
        have hw : |(3250885291/10000000000 : ℝ)|=(3250885291/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-26326191/2000000000 : ℝ)|^69 ≤ (178068485547/50000000000000 : ℝ)^53
        have hw : |(-26326191/2000000000 : ℝ)|=(26326191/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c308062_s2 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (156711/100000 : ℝ) (11517/6250 : ℝ) (3861/5000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, false]])
    (hprev1 : (0 : ℝ) ≤ ((8331/10000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(8331/10000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(82979/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(82979/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-3409/5000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-3409/5000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((6951/10000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(6951/10000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(1741/2500 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(1741/2500 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-26247/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-26247/50000 : ℝ)*X 1 2) := by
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
  have main1 : (3861/5000 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (3861/5000 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((1 : ℝ)*(X 0 2+X 2 2)) ∧ ((1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((1 : ℝ)*pair X 1 2) ∧ ((1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (3861/5000 : ℝ)*P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (3861/5000 : ℝ)*P 2 ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((1 : ℝ)*(X 0 1+X 1 1)) ∧ ((1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((1 : ℝ)*pair X 2 1) ∧ ((1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base7 : ((1 : ℝ)*T) ≤ (11517/6250 : ℝ) := by
    linarith only [f.Tcap]
  have base11 : ((1 : ℝ)*X 0 1+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    linarith only [(f.coord 0 1).2]
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
  have base59 : ((-1 : ℝ)*X 0 1+(-1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
    linarith only [order2.1]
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
  rcases hprev1 with ⟨ratio_s1_0,ratio_s1_1,ratio_s1_2⟩
  have s2_pow0 : (8331/10000 : ℝ) ^ (17/4 : ℝ) ≤ (23010858711842081733/50000000000000000000 : ℝ) := by
    have hpowers : (8331/10000 : ℝ)^17 ≤ (23010858711842081733/50000000000000000000 : ℝ)^4 := by
      have hnat : (8331 : ℕ)^17*50000000000000000000^4 ≤ 23010858711842081733^4*10000^17 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        8331 10000 23010858711842081733 50000000000000000000 17 4 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (8331/10000 : ℝ)) (X := (23010858711842081733/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s2_corner0a : (73010858711842081733/50000000000000000000 : ℝ) ≤ (10931668649877899/10000000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (73010858711842081733/50000000000000000000 : ℝ)^4 ≤ (10931668649877899/10000000000000000 : ℝ)^17 := by
      have hnat : (73010858711842081733 : ℕ)^4*10000000000000000^17 ≤ 10931668649877899^17*50000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        73010858711842081733 50000000000000000000 10931668649877899 10000000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10931668649877899/10000000000000000 : ℝ)) (X := (73010858711842081733/50000000000000000000 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s2_corner0b : (48010858711842081733/25000000000000000000 : ℝ) ≤ (5829780878318483/5000000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (48010858711842081733/25000000000000000000 : ℝ)^4 ≤ (5829780878318483/5000000000000000 : ℝ)^17 := by
      have hnat : (48010858711842081733 : ℕ)^4*5000000000000000^17 ≤ 5829780878318483^17*25000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        48010858711842081733 25000000000000000000 5829780878318483 5000000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5829780878318483/5000000000000000 : ℝ)) (X := (48010858711842081733/25000000000000000000 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have major_s2_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(931668649877899/8331000000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(727893106759067/8331000000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (17/4 : ℝ)) (rho := (8331/10000 : ℝ)) (alpha := (931668649877899/8331000000000000 : ℝ)) (beta := (727893106759067/8331000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s2_pow0,s2_corner0a]) (by linarith only [s2_pow0,s2_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, false]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (8331/10000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s1_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(931668649877899/8331000000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(727893106759067/8331000000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s2_pow1 : (82979/100000 : ℝ) ^ (17/4 : ℝ) ≤ (11312402387895590609/25000000000000000000 : ℝ) := by
    have hpowers : (82979/100000 : ℝ)^17 ≤ (11312402387895590609/25000000000000000000 : ℝ)^4 := by
      have hnat : (82979 : ℕ)^17*25000000000000000000^4 ≤ 11312402387895590609^4*100000^17 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        82979 100000 11312402387895590609 25000000000000000000 17 4 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (82979/100000 : ℝ)) (X := (11312402387895590609/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s2_corner1a : (36312402387895590609/25000000000000000000 : ℝ) ≤ (2729510116877633/2500000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (36312402387895590609/25000000000000000000 : ℝ)^4 ≤ (2729510116877633/2500000000000000 : ℝ)^17 := by
      have hnat : (36312402387895590609 : ℕ)^4*2500000000000000^17 ≤ 2729510116877633^17*25000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        36312402387895590609 25000000000000000000 2729510116877633 2500000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2729510116877633/2500000000000000 : ℝ)) (X := (36312402387895590609/25000000000000000000 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s2_corner1b : (23812402387895590609/12500000000000000000 : ℝ) ≤ (1163743379933973/1000000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (23812402387895590609/12500000000000000000 : ℝ)^4 ≤ (1163743379933973/1000000000000000 : ℝ)^17 := by
      have hnat : (23812402387895590609 : ℕ)^4*1000000000000000^17 ≤ 1163743379933973^17*12500000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        23812402387895590609 12500000000000000000 1163743379933973 1000000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1163743379933973/1000000000000000 : ℝ)) (X := (23812402387895590609/12500000000000000000 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have major_s2_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(229510116877633/2074475000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(27668974301123/319150000000000 : ℝ)*((1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (17/4 : ℝ)) (rho := (82979/100000 : ℝ)) (alpha := (229510116877633/2074475000000000 : ℝ)) (beta := (27668974301123/319150000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s2_pow1,s2_corner1a]) (by linarith only [s2_pow1,s2_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, false]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (82979/100000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s1_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(229510116877633/2074475000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(27668974301123/319150000000000 : ℝ)*((1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s2_pow2 : (3409/5000 : ℝ) ^ (17/4 : ℝ) ≤ (19635512303962992021/100000000000000000000 : ℝ) := by
    have hpowers : (3409/5000 : ℝ)^17 ≤ (19635512303962992021/100000000000000000000 : ℝ)^4 := by
      have hnat : (3409 : ℕ)^17*100000000000000000000^4 ≤ 19635512303962992021^4*5000^17 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3409 5000 19635512303962992021 100000000000000000000 17 4 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (3409/5000 : ℝ)) (X := (19635512303962992021/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s2_corner2a : (119635512303962992021/100000000000000000000 : ℝ) ≤ (5215428922544733/5000000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (119635512303962992021/100000000000000000000 : ℝ)^4 ≤ (5215428922544733/5000000000000000 : ℝ)^17 := by
      have hnat : (119635512303962992021 : ℕ)^4*5000000000000000^17 ≤ 5215428922544733^17*100000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        119635512303962992021 100000000000000000000 5215428922544733 5000000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5215428922544733/5000000000000000 : ℝ)) (X := (119635512303962992021/100000000000000000000 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s2_corner2b : (69635512303962992021/50000000000000000000 : ℝ) ≤ (10810594888752329/10000000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (69635512303962992021/50000000000000000000 : ℝ)^4 ≤ (10810594888752329/10000000000000000 : ℝ)^17 := by
      have hnat : (69635512303962992021 : ℕ)^4*10000000000000000^17 ≤ 10810594888752329^17*50000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        69635512303962992021 50000000000000000000 10810594888752329 10000000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10810594888752329/10000000000000000 : ℝ)) (X := (69635512303962992021/50000000000000000000 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have major_s2_2 : P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2))+(215428922544733/3409000000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(379737043662863/6818000000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (17/4 : ℝ)) (rho := (3409/5000 : ℝ)) (alpha := (215428922544733/3409000000000000 : ℝ)) (beta := (379737043662863/6818000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s2_pow2,s2_corner2a]) (by linarith only [s2_pow2,s2_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, false]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (3409/5000 : ℝ)*((-1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s1_2])
    change lpNorm p (pair X 2) ≤ ((-1 : ℝ)*pair X 2 2)+(215428922544733/3409000000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(379737043662863/6818000000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s2_0 : ((-33790213/250000000 : ℝ)*X 0 0+(4994502163/10000000000 : ℝ)*X 0 1+(-60613929/100000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c308062_s2_s2_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_1 : ((20092461/40000000 : ℝ)*X 1 0+(-685823859/5000000000 : ℝ)*X 1 1+(-376348373/625000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c308062_s2_s2_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_2 : ((5363160301/10000000000 : ℝ)*X 2 0+(5396864019/10000000000 : ℝ)*X 2 1+(225604157/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c308062_s2_s2_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_7 : ((-1470287667/10000000000 : ℝ)*X 0 0+(101307169/312500000 : ℝ)*X 0 1+(-7493577561/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c308062_s2_s2_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_8 : ((3651778841/10000000000 : ℝ)*X 1 0+(-228527789/2500000000 : ℝ)*X 1 1+(-7488029153/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c308062_s2_s2_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_9 : ((38775501/100000000 : ℝ)*X 2 0+(350145397/500000000 : ℝ)*X 2 1+(717181369/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c308062_s2_s2_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_13 : ((4273514957/10000000000 : ℝ)*X 0 0+(7346116663/10000000000 : ℝ)*X 0 1+(-1804307/2500000000 : ℝ)*X 0 2+(4273514957/10000000000 : ℝ)*X 1 0+(7346116663/10000000000 : ℝ)*X 1 1+(-1804307/2500000000 : ℝ)*X 1 2+(4273514957/10000000000 : ℝ)*X 2 0+(7346116663/10000000000 : ℝ)*X 2 1+(-1804307/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c308062_s2_s2_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_14 : ((-17984459/200000000 : ℝ)*X 0 0+(3605603327/10000000000 : ℝ)*X 0 1+(-753296459/1000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c308062_s2_s2_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_15 : ((4999657/15625000 : ℝ)*X 1 0+(-1468253327/10000000000 : ℝ)*X 1 1+(-3763692789/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c308062_s2_s2_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_16 : ((3417425091/5000000000 : ℝ)*X 2 0+(406904183/1000000000 : ℝ)*X 2 1+(57765951/400000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c308062_s2_s2_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_20 : ((7648597231/10000000000 : ℝ)*X 0 0+(1954976053/5000000000 : ℝ)*X 0 1+(-9714647/10000000000 : ℝ)*X 0 2+(7648597231/10000000000 : ℝ)*X 1 0+(1954976053/5000000000 : ℝ)*X 1 1+(-9714647/10000000000 : ℝ)*X 1 2+(7648597231/10000000000 : ℝ)*X 2 0+(1954976053/5000000000 : ℝ)*X 2 1+(-9714647/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c308062_s2_s2_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_21 : ((-141966497/5000000000 : ℝ)*X 0 0+(6273763147/10000000000 : ℝ)*X 0 1+(-5371870149/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c308062_s2_s2_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_22 : ((1640529473/2500000000 : ℝ)*X 1 0+(-112615871/2000000000 : ℝ)*X 1 1+(-2466473631/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c308062_s2_s2_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_23 : ((1955426739/5000000000 : ℝ)*X 2 0+(6705875313/10000000000 : ℝ)*X 2 1+(14442601/78125000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c308062_s2_s2_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_27 : ((8139194267/10000000000 : ℝ)*X 0 0+(3250885291/10000000000 : ℝ)*X 0 1+(-26326191/2000000000 : ℝ)*X 0 2+(8139194267/10000000000 : ℝ)*X 1 0+(3250885291/10000000000 : ℝ)*X 1 1+(-26326191/2000000000 : ℝ)*X 1 2+(8139194267/10000000000 : ℝ)*X 2 0+(3250885291/10000000000 : ℝ)*X 2 1+(-26326191/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c308062_s2_s2_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s2_0 : (0 : ℝ) ≤ ((6951/10000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(6951/10000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (37813272712807070900882997/10102693250000000000000000000000 : ℝ) := by norm_num
    linear_combination (306726556487/500000000000 : ℝ)*(base7) + (52208772109/1000000000000 : ℝ)*(base60) + (654453416589/250000000000 : ℝ)*(major_s2_0) + (654453416589/250000000000 : ℝ)*(major_s2_1) + (654453416589/250000000000 : ℝ)*(major_s2_2) + (3370151/1000000000000 : ℝ)*(sp_s2_0) + (1973939/1000000000000 : ℝ)*(sp_s2_1) + (3188315280869/1000000000000 : ℝ)*(sp_s2_7) + (398542965733/125000000000 : ℝ)*(sp_s2_8) + (1594172986847/500000000000 : ℝ)*(sp_s2_9) + (1141962649153/500000000000 : ℝ)*(sp_s2_13) + (2780861/100000000000 : ℝ)*(sp_s2_14) + (189957/250000000000 : ℝ)*(sp_s2_22) + (485937/1000000000000 : ℝ)*(sp_s2_23) + (417618046333/250000000000 : ℝ)*(f.failure) + (3188346459631/1000000000000 : ℝ)*(f.sum) + (823026257527137563/5051346625000000000000000000000 : ℝ)*base62 + (128139718213351/243500000000000000000000000 : ℝ)*base65 + (74660518164757/319150000000000000000000000 : ℝ)*base66 + (56481296753209/121750000000000000000000000 : ℝ)*base68 + (72832067550358983/135239900000000000000000000000 : ℝ)*base71 + (323155255268221/694250000000000000000000000 : ℝ)*base73 + (29366207566277/129654687500000000000000000 : ℝ)*base74 + (65137263071369/347125000000000000000000000 : ℝ)*base76 + (411797370309126677/4431397750000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base80 + (9237/25000000000000000 : ℝ)*base86 + (9237/25000000000000000 : ℝ)*base88 + (9237/25000000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s2_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(1741/2500 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(1741/2500 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (3880116329730600386113324673/269761338031250000000000000000000 : ℝ) := by norm_num
    linear_combination (624129461081/1000000000000 : ℝ)*(base7) + (196181/200000000000 : ℝ)*(base59) + (636356158711/250000000000 : ℝ)*(major_s2_0) + (636356158711/250000000000 : ℝ)*(major_s2_1) + (636356158711/250000000000 : ℝ)*(major_s2_2) + (669591/100000000000 : ℝ)*(sp_s2_0) + (33267/8000000000 : ℝ)*(sp_s2_1) + (5851951/1000000000000 : ℝ)*(sp_s2_2) + (114992341/1000000000000 : ℝ)*(sp_s2_8) + (3083193007003/1000000000000 : ℝ)*(sp_s2_14) + (3083080552197/1000000000000 : ℝ)*(sp_s2_15) + (3083193850961/1000000000000 : ℝ)*(sp_s2_16) + (1124194264563/500000000000 : ℝ)*(sp_s2_20) + (10212021/500000000000 : ℝ)*(sp_s2_27) + (812139746043/500000000000 : ℝ)*(f.failure) + (24087497679/7812500000 : ℝ)*(f.sum) + (46108698308381077/777130250000000000000000000000 : ℝ)*base63 + (16666002504351/243500000000000000000000000 : ℝ)*base64 + (212552181717/12275000000000000000000000 : ℝ)*base67 + (1391297687649/7609375000000000000000000 : ℝ)*base69 + (55231917606311699/405719700000000000000000000000 : ℝ)*base70 + (32007571292581/1041375000000000000000000000 : ℝ)*base73 + (215458772726013/319150000000000000000000000 : ℝ)*base75 + (682641312455507/1041375000000000000000000000 : ℝ)*base77 + (36400694349913753/255657562500000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base81 + (1/1000000000000 : ℝ)*base83 + (55427/50000000000000000 : ℝ)*base86 + (55427/50000000000000000 : ℝ)*base88 + (55427/50000000000000000 : ℝ)*base90 + (1/1000000000000 : ℝ)*base93 + hcertificate_margin
  have ratio_s2_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-26247/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-26247/50000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (725518246902454609539211569711/157109003269400000000000000000000000 : ℝ) := by norm_num
    linear_combination (260870060747/1000000000000 : ℝ)*(base7) + (6387401/1000000000000 : ℝ)*(base11) + (35945636717/250000000000 : ℝ)*(base39) + (1833/12500000000 : ℝ)*(base59) + (2551904655099/1000000000000 : ℝ)*(major_s2_0) + (2551904655099/1000000000000 : ℝ)*(major_s2_1) + (2551904655099/1000000000000 : ℝ)*(major_s2_2) + (11138209/1000000000000 : ℝ)*(sp_s2_0) + (3460941/500000000000 : ℝ)*(sp_s2_2) + (28666767/500000000000 : ℝ)*(sp_s2_9) + (3315138914053/1000000000000 : ℝ)*(sp_s2_21) + (3315156439663/1000000000000 : ℝ)*(sp_s2_22) + (3315092184247/1000000000000 : ℝ)*(sp_s2_23) + (377856913171/200000000000 : ℝ)*(sp_s2_27) + (407103626277/250000000000 : ℝ)*(f.failure) + (3315156439663/1000000000000 : ℝ)*(f.sum) + (117340331805370037087/282875411000000000000000000000000 : ℝ)*base62 + (3144883582344963/6818000000000000000000000000 : ℝ)*base64 + (31631675850807/319150000000000000000000000 : ℝ)*base67 + (2074959120809333/3409000000000000000000000000 : ℝ)*base68 + (235280792587023369/3786717200000000000000000000000 : ℝ)*base70 + (1172927543292911/2777000000000000000000000000 : ℝ)*base73 + (2345587552399201/4148950000000000000000000000 : ℝ)*base74 + (1314347980216133/2777000000000000000000000000 : ℝ)*base76 + (2465525144025786893/17725591000000000000000000000000 : ℝ)*base79 + (19947/25000000000000000 : ℝ)*base87 + (19947/25000000000000000 : ℝ)*base89 + (19947/25000000000000000 : ℝ)*base91 + hcertificate_margin
  exact ⟨ratio_s2_0,ratio_s2_1,ratio_s2_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (156711/100000 : ℝ) (11517/6250 : ℝ) (3861/5000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, false]])
    (hprev1 : (0 : ℝ) ≤ ((8331/10000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(8331/10000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(82979/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(82979/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-3409/5000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-3409/5000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((6951/10000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(6951/10000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(1741/2500 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(1741/2500 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-26247/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-26247/50000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c308062_s2 p hpa hpb X hX hprev1

#print axioms solution

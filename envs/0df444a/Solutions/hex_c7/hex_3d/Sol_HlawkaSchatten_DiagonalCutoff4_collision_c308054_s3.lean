-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c308054_s3
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T21:37:01.194989+00:00
-- url     : https://prove2.me/submissions/ba549a41-799a-4b66-816b-d09f6d0f8dcb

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
theorem collision_support_c308054_s3_s3_0 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-247380919/2000000000 : ℝ)*x 0 + (225539123/500000000 : ℝ)*x 1 + (-3288156173/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (247380919/2000000000 : ℝ)^69 ≤ (1645373503217/25000000000000 : ℝ)^53 := by
    have hnat : (247380919 : ℕ)^69*25000000000000^53 ≤ 1645373503217^53*2000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      247380919 2000000000 1645373503217 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (225539123/500000000 : ℝ)^69 ≤ (35471135638301/100000000000000 : ℝ)^53 := by
    have hnat : (225539123 : ℕ)^69*100000000000000^53 ≤ 35471135638301^53*500000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      225539123 500000000 35471135638301 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3288156173/5000000000 : ℝ)^69 ≤ (14486842583763/25000000000000 : ℝ)^53 := by
    have hnat : (3288156173 : ℕ)^69*25000000000000^53 ≤ 14486842583763^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3288156173 5000000000 14486842583763 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-247380919/2000000000 : ℝ), (225539123/500000000 : ℝ), (-3288156173/5000000000 : ℝ)] ![(1645373503217/25000000000000 : ℝ), (35471135638301/100000000000000 : ℝ), (14486842583763/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-247380919/2000000000 : ℝ)|^69 ≤ (1645373503217/25000000000000 : ℝ)^53
        have hw : |(-247380919/2000000000 : ℝ)|=(247380919/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(225539123/500000000 : ℝ)|^69 ≤ (35471135638301/100000000000000 : ℝ)^53
        have hw : |(225539123/500000000 : ℝ)|=(225539123/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-3288156173/5000000000 : ℝ)|^69 ≤ (14486842583763/25000000000000 : ℝ)^53
        have hw : |(-3288156173/5000000000 : ℝ)|=(3288156173/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s3_s3_1 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1120335391/2000000000 : ℝ)*x 0 + (-299458057/1250000000 : ℝ)*x 1 + (-939824469/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1120335391/2000000000 : ℝ)^69 ≤ (5878257668351/12500000000000 : ℝ)^53 := by
    have hnat : (1120335391 : ℕ)^69*12500000000000^53 ≤ 5878257668351^53*2000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1120335391 2000000000 5878257668351 12500000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (299458057/1250000000 : ℝ)^69 ≤ (15562626401093/100000000000000 : ℝ)^53 := by
    have hnat : (299458057 : ℕ)^69*100000000000000^53 ≤ 15562626401093^53*1250000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      299458057 1250000000 15562626401093 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (939824469/2000000000 : ℝ)^69 ≤ (18705656117121/50000000000000 : ℝ)^53 := by
    have hnat : (939824469 : ℕ)^69*50000000000000^53 ≤ 18705656117121^53*2000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      939824469 2000000000 18705656117121 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1120335391/2000000000 : ℝ), (-299458057/1250000000 : ℝ), (-939824469/2000000000 : ℝ)] ![(5878257668351/12500000000000 : ℝ), (15562626401093/100000000000000 : ℝ), (18705656117121/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1120335391/2000000000 : ℝ)|^69 ≤ (5878257668351/12500000000000 : ℝ)^53
        have hw : |(1120335391/2000000000 : ℝ)|=(1120335391/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-299458057/1250000000 : ℝ)|^69 ≤ (15562626401093/100000000000000 : ℝ)^53
        have hw : |(-299458057/1250000000 : ℝ)|=(299458057/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-939824469/2000000000 : ℝ)|^69 ≤ (18705656117121/50000000000000 : ℝ)^53
        have hw : |(-939824469/2000000000 : ℝ)|=(939824469/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s3_s3_2 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2631685447/5000000000 : ℝ)*x 0 + (2606984963/5000000000 : ℝ)*x 1 + (2184804317/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2631685447/5000000000 : ℝ)^69 ≤ (10840698312251/25000000000000 : ℝ)^53 := by
    have hnat : (2631685447 : ℕ)^69*25000000000000^53 ≤ 10840698312251^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2631685447 5000000000 10840698312251 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2606984963/5000000000 : ℝ)^69 ≤ (10708421140453/25000000000000 : ℝ)^53 := by
    have hnat : (2606984963 : ℕ)^69*25000000000000^53 ≤ 10708421140453^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2606984963 5000000000 10708421140453 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2184804317/10000000000 : ℝ)^69 ≤ (13803522179733/100000000000000 : ℝ)^53 := by
    have hnat : (2184804317 : ℕ)^69*100000000000000^53 ≤ 13803522179733^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2184804317 10000000000 13803522179733 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2631685447/5000000000 : ℝ), (2606984963/5000000000 : ℝ), (2184804317/10000000000 : ℝ)] ![(10840698312251/25000000000000 : ℝ), (10708421140453/25000000000000 : ℝ), (13803522179733/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2631685447/5000000000 : ℝ)|^69 ≤ (10840698312251/25000000000000 : ℝ)^53
        have hw : |(2631685447/5000000000 : ℝ)|=(2631685447/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2606984963/5000000000 : ℝ)|^69 ≤ (10708421140453/25000000000000 : ℝ)^53
        have hw : |(2606984963/5000000000 : ℝ)|=(2606984963/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2184804317/10000000000 : ℝ)|^69 ≤ (13803522179733/100000000000000 : ℝ)^53
        have hw : |(2184804317/10000000000 : ℝ)|=(2184804317/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s3_s3_7 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-98579127/1000000000 : ℝ)*x 0 + (3893589311/10000000000 : ℝ)*x 1 + (-7251865623/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (98579127/1000000000 : ℝ)^69 ≤ (244901781049/5000000000000 : ℝ)^53 := by
    have hnat : (98579127 : ℕ)^69*5000000000000^53 ≤ 244901781049^53*1000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      98579127 1000000000 244901781049 5000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3893589311/10000000000 : ℝ)^69 ≤ (5857499425463/20000000000000 : ℝ)^53 := by
    have hnat : (3893589311 : ℕ)^69*20000000000000^53 ≤ 5857499425463^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3893589311 10000000000 5857499425463 20000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (7251865623/10000000000 : ℝ)^69 ≤ (13162893447531/20000000000000 : ℝ)^53 := by
    have hnat : (7251865623 : ℕ)^69*20000000000000^53 ≤ 13162893447531^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7251865623 10000000000 13162893447531 20000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-98579127/1000000000 : ℝ), (3893589311/10000000000 : ℝ), (-7251865623/10000000000 : ℝ)] ![(244901781049/5000000000000 : ℝ), (5857499425463/20000000000000 : ℝ), (13162893447531/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-98579127/1000000000 : ℝ)|^69 ≤ (244901781049/5000000000000 : ℝ)^53
        have hw : |(-98579127/1000000000 : ℝ)|=(98579127/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3893589311/10000000000 : ℝ)|^69 ≤ (5857499425463/20000000000000 : ℝ)^53
        have hw : |(3893589311/10000000000 : ℝ)|=(3893589311/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-7251865623/10000000000 : ℝ)|^69 ≤ (13162893447531/20000000000000 : ℝ)^53
        have hw : |(-7251865623/10000000000 : ℝ)|=(7251865623/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s3_s3_8 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5193624157/10000000000 : ℝ)*x 0 + (-1352471269/10000000000 : ℝ)*x 1 + (-1174199467/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5193624157/10000000000 : ℝ)^69 ≤ (2663513135389/6250000000000 : ℝ)^53 := by
    have hnat : (5193624157 : ℕ)^69*6250000000000^53 ≤ 2663513135389^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5193624157 10000000000 2663513135389 6250000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1352471269/10000000000 : ℝ)^69 ≤ (231034641423/3125000000000 : ℝ)^53 := by
    have hnat : (1352471269 : ℕ)^69*3125000000000^53 ≤ 231034641423^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1352471269 10000000000 231034641423 3125000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1174199467/2000000000 : ℝ)^69 ≤ (9998136258763/20000000000000 : ℝ)^53 := by
    have hnat : (1174199467 : ℕ)^69*20000000000000^53 ≤ 9998136258763^53*2000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1174199467 2000000000 9998136258763 20000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5193624157/10000000000 : ℝ), (-1352471269/10000000000 : ℝ), (-1174199467/2000000000 : ℝ)] ![(2663513135389/6250000000000 : ℝ), (231034641423/3125000000000 : ℝ), (9998136258763/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5193624157/10000000000 : ℝ)|^69 ≤ (2663513135389/6250000000000 : ℝ)^53
        have hw : |(5193624157/10000000000 : ℝ)|=(5193624157/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1352471269/10000000000 : ℝ)|^69 ≤ (231034641423/3125000000000 : ℝ)^53
        have hw : |(-1352471269/10000000000 : ℝ)|=(1352471269/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1174199467/2000000000 : ℝ)|^69 ≤ (9998136258763/20000000000000 : ℝ)^53
        have hw : |(-1174199467/2000000000 : ℝ)|=(1174199467/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s3_s3_9 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1183513437/2500000000 : ℝ)*x 0 + (1615365419/2500000000 : ℝ)*x 1 + (1091539703/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1183513437/2500000000 : ℝ)^69 ≤ (9443443380401/25000000000000 : ℝ)^53 := by
    have hnat : (1183513437 : ℕ)^69*25000000000000^53 ≤ 9443443380401^53*2500000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1183513437 2500000000 9443443380401 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1615365419/2500000000 : ℝ)^69 ≤ (11326667032299/20000000000000 : ℝ)^53 := by
    have hnat : (1615365419 : ℕ)^69*20000000000000^53 ≤ 11326667032299^53*2500000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1615365419 2500000000 11326667032299 20000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1091539703/10000000000 : ℝ)^69 ≤ (5592891296821/100000000000000 : ℝ)^53 := by
    have hnat : (1091539703 : ℕ)^69*100000000000000^53 ≤ 5592891296821^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1091539703 10000000000 5592891296821 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1183513437/2500000000 : ℝ), (1615365419/2500000000 : ℝ), (1091539703/10000000000 : ℝ)] ![(9443443380401/25000000000000 : ℝ), (11326667032299/20000000000000 : ℝ), (5592891296821/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1183513437/2500000000 : ℝ)|^69 ≤ (9443443380401/25000000000000 : ℝ)^53
        have hw : |(1183513437/2500000000 : ℝ)|=(1183513437/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1615365419/2500000000 : ℝ)|^69 ≤ (11326667032299/20000000000000 : ℝ)^53
        have hw : |(1615365419/2500000000 : ℝ)|=(1615365419/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1091539703/10000000000 : ℝ)|^69 ≤ (5592891296821/100000000000000 : ℝ)^53
        have hw : |(1091539703/10000000000 : ℝ)|=(1091539703/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s3_s3_13 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2451755721/5000000000 : ℝ)*x 0 + (198617869/312500000 : ℝ)*x 1 + (-251384381/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2451755721/5000000000 : ℝ)^69 ≤ (39543526961869/100000000000000 : ℝ)^53 := by
    have hnat : (2451755721 : ℕ)^69*100000000000000^53 ≤ 39543526961869^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2451755721 5000000000 39543526961869 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (198617869/312500000 : ℝ)^69 ≤ (55430322401731/100000000000000 : ℝ)^53 := by
    have hnat : (198617869 : ℕ)^69*100000000000000^53 ≤ 55430322401731^53*312500000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      198617869 312500000 55430322401731 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (251384381/2500000000 : ℝ)^69 ≤ (5026150620927/100000000000000 : ℝ)^53 := by
    have hnat : (251384381 : ℕ)^69*100000000000000^53 ≤ 5026150620927^53*2500000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      251384381 2500000000 5026150620927 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2451755721/5000000000 : ℝ), (198617869/312500000 : ℝ), (-251384381/2500000000 : ℝ)] ![(39543526961869/100000000000000 : ℝ), (55430322401731/100000000000000 : ℝ), (5026150620927/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2451755721/5000000000 : ℝ)|^69 ≤ (39543526961869/100000000000000 : ℝ)^53
        have hw : |(2451755721/5000000000 : ℝ)|=(2451755721/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(198617869/312500000 : ℝ)|^69 ≤ (55430322401731/100000000000000 : ℝ)^53
        have hw : |(198617869/312500000 : ℝ)|=(198617869/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-251384381/2500000000 : ℝ)|^69 ≤ (5026150620927/100000000000000 : ℝ)^53
        have hw : |(-251384381/2500000000 : ℝ)|=(251384381/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s3_s3_14 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-82986001/2000000000 : ℝ)*x 0 + (33854519/78125000 : ℝ)*x 1 + (-7161305821/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (82986001/2000000000 : ℝ)^69 ≤ (793834013717/50000000000000 : ℝ)^53 := by
    have hnat : (82986001 : ℕ)^69*50000000000000^53 ≤ 793834013717^53*2000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      82986001 2000000000 793834013717 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (33854519/78125000 : ℝ)^69 ≤ (16832916697657/50000000000000 : ℝ)^53 := by
    have hnat : (33854519 : ℕ)^69*50000000000000^53 ≤ 16832916697657^53*78125000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      33854519 78125000 16832916697657 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (7161305821/10000000000 : ℝ)^69 ≤ (32373249280013/50000000000000 : ℝ)^53 := by
    have hnat : (7161305821 : ℕ)^69*50000000000000^53 ≤ 32373249280013^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7161305821 10000000000 32373249280013 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-82986001/2000000000 : ℝ), (33854519/78125000 : ℝ), (-7161305821/10000000000 : ℝ)] ![(793834013717/50000000000000 : ℝ), (16832916697657/50000000000000 : ℝ), (32373249280013/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-82986001/2000000000 : ℝ)|^69 ≤ (793834013717/50000000000000 : ℝ)^53
        have hw : |(-82986001/2000000000 : ℝ)|=(82986001/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(33854519/78125000 : ℝ)|^69 ≤ (16832916697657/50000000000000 : ℝ)^53
        have hw : |(33854519/78125000 : ℝ)|=(33854519/78125000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-7161305821/10000000000 : ℝ)|^69 ≤ (32373249280013/50000000000000 : ℝ)^53
        have hw : |(-7161305821/10000000000 : ℝ)|=(7161305821/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s3_s3_15 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (191428763/400000000 : ℝ)*x 0 + (-378077243/2000000000 : ℝ)*x 1 + (-5894907489/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (191428763/400000000 : ℝ)^69 ≤ (957783823177/2500000000000 : ℝ)^53 := by
    have hnat : (191428763 : ℕ)^69*2500000000000^53 ≤ 957783823177^53*400000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      191428763 400000000 957783823177 2500000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (378077243/2000000000 : ℝ)^69 ≤ (2858187489101/25000000000000 : ℝ)^53 := by
    have hnat : (378077243 : ℕ)^69*25000000000000^53 ≤ 2858187489101^53*2000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      378077243 2000000000 2858187489101 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5894907489/10000000000 : ℝ)^69 ≤ (50255897101789/100000000000000 : ℝ)^53 := by
    have hnat : (5894907489 : ℕ)^69*100000000000000^53 ≤ 50255897101789^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5894907489 10000000000 50255897101789 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(191428763/400000000 : ℝ), (-378077243/2000000000 : ℝ), (-5894907489/10000000000 : ℝ)] ![(957783823177/2500000000000 : ℝ), (2858187489101/25000000000000 : ℝ), (50255897101789/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(191428763/400000000 : ℝ)|^69 ≤ (957783823177/2500000000000 : ℝ)^53
        have hw : |(191428763/400000000 : ℝ)|=(191428763/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-378077243/2000000000 : ℝ)|^69 ≤ (2858187489101/25000000000000 : ℝ)^53
        have hw : |(-378077243/2000000000 : ℝ)|=(378077243/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-5894907489/10000000000 : ℝ)|^69 ≤ (50255897101789/100000000000000 : ℝ)^53
        have hw : |(-5894907489/10000000000 : ℝ)|=(5894907489/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s3_s3_16 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (6526827331/10000000000 : ℝ)*x 0 + (4677342951/10000000000 : ℝ)*x 1 + (1067629591/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6526827331/10000000000 : ℝ)^69 ≤ (14345085812539/25000000000000 : ℝ)^53 := by
    have hnat : (6526827331 : ℕ)^69*25000000000000^53 ≤ 14345085812539^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6526827331 10000000000 14345085812539 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4677342951/10000000000 : ℝ)^69 ≤ (7437146410789/20000000000000 : ℝ)^53 := by
    have hnat : (4677342951 : ℕ)^69*20000000000000^53 ≤ 7437146410789^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4677342951 10000000000 7437146410789 20000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1067629591/10000000000 : ℝ)^69 ≤ (5433924681721/100000000000000 : ℝ)^53 := by
    have hnat : (1067629591 : ℕ)^69*100000000000000^53 ≤ 5433924681721^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1067629591 10000000000 5433924681721 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6526827331/10000000000 : ℝ), (4677342951/10000000000 : ℝ), (1067629591/10000000000 : ℝ)] ![(14345085812539/25000000000000 : ℝ), (7437146410789/20000000000000 : ℝ), (5433924681721/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6526827331/10000000000 : ℝ)|^69 ≤ (14345085812539/25000000000000 : ℝ)^53
        have hw : |(6526827331/10000000000 : ℝ)|=(6526827331/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4677342951/10000000000 : ℝ)|^69 ≤ (7437146410789/20000000000000 : ℝ)^53
        have hw : |(4677342951/10000000000 : ℝ)|=(4677342951/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1067629591/10000000000 : ℝ)|^69 ≤ (5433924681721/100000000000000 : ℝ)^53
        have hw : |(1067629591/10000000000 : ℝ)|=(1067629591/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s3_s3_20 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1262637023/2000000000 : ℝ)*x 0 + (4826208147/10000000000 : ℝ)*x 1 + (-1198811771/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1262637023/2000000000 : ℝ)^69 ≤ (54947279066407/100000000000000 : ℝ)^53 := by
    have hnat : (1262637023 : ℕ)^69*100000000000000^53 ≤ 54947279066407^53*2000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1262637023 2000000000 54947279066407 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4826208147/10000000000 : ℝ)^69 ≤ (19366935116847/50000000000000 : ℝ)^53 := by
    have hnat : (4826208147 : ℕ)^69*50000000000000^53 ≤ 19366935116847^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4826208147 10000000000 19366935116847 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1198811771/10000000000 : ℝ)^69 ≤ (1579712669169/25000000000000 : ℝ)^53 := by
    have hnat : (1198811771 : ℕ)^69*25000000000000^53 ≤ 1579712669169^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1198811771 10000000000 1579712669169 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1262637023/2000000000 : ℝ), (4826208147/10000000000 : ℝ), (-1198811771/10000000000 : ℝ)] ![(54947279066407/100000000000000 : ℝ), (19366935116847/50000000000000 : ℝ), (1579712669169/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1262637023/2000000000 : ℝ)|^69 ≤ (54947279066407/100000000000000 : ℝ)^53
        have hw : |(1262637023/2000000000 : ℝ)|=(1262637023/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4826208147/10000000000 : ℝ)|^69 ≤ (19366935116847/50000000000000 : ℝ)^53
        have hw : |(4826208147/10000000000 : ℝ)|=(4826208147/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1198811771/10000000000 : ℝ)|^69 ≤ (1579712669169/25000000000000 : ℝ)^53
        have hw : |(-1198811771/10000000000 : ℝ)|=(1198811771/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s3_s3_21 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-19645153/1000000000 : ℝ)*x 0 + (83670441/156250000 : ℝ)*x 1 + (-790314467/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (19645153/1000000000 : ℝ)^69 ≤ (299903664027/50000000000000 : ℝ)^53 := by
    have hnat : (19645153 : ℕ)^69*50000000000000^53 ≤ 299903664027^53*1000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      19645153 1000000000 299903664027 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (83670441/156250000 : ℝ)^69 ≤ (22173582053573/50000000000000 : ℝ)^53 := by
    have hnat : (83670441 : ℕ)^69*50000000000000^53 ≤ 22173582053573^53*156250000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      83670441 156250000 22173582053573 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (790314467/1250000000 : ℝ)^69 ≤ (55053028555951/100000000000000 : ℝ)^53 := by
    have hnat : (790314467 : ℕ)^69*100000000000000^53 ≤ 55053028555951^53*1250000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      790314467 1250000000 55053028555951 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-19645153/1000000000 : ℝ), (83670441/156250000 : ℝ), (-790314467/1250000000 : ℝ)] ![(299903664027/50000000000000 : ℝ), (22173582053573/50000000000000 : ℝ), (55053028555951/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-19645153/1000000000 : ℝ)|^69 ≤ (299903664027/50000000000000 : ℝ)^53
        have hw : |(-19645153/1000000000 : ℝ)|=(19645153/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(83670441/156250000 : ℝ)|^69 ≤ (22173582053573/50000000000000 : ℝ)^53
        have hw : |(83670441/156250000 : ℝ)|=(83670441/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-790314467/1250000000 : ℝ)|^69 ≤ (55053028555951/100000000000000 : ℝ)^53
        have hw : |(-790314467/1250000000 : ℝ)|=(790314467/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s3_s3_22 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (6720225283/10000000000 : ℝ)*x 0 + (-1630404607/10000000000 : ℝ)*x 1 + (-4063938417/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6720225283/10000000000 : ℝ)^69 ≤ (29801854861907/50000000000000 : ℝ)^53 := by
    have hnat : (6720225283 : ℕ)^69*50000000000000^53 ≤ 29801854861907^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6720225283 10000000000 29801854861907 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1630404607/10000000000 : ℝ)^69 ≤ (1885939568947/20000000000000 : ℝ)^53 := by
    have hnat : (1630404607 : ℕ)^69*20000000000000^53 ≤ 1885939568947^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1630404607 10000000000 1885939568947 20000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4063938417/10000000000 : ℝ)^69 ≤ (30966592425847/100000000000000 : ℝ)^53 := by
    have hnat : (4063938417 : ℕ)^69*100000000000000^53 ≤ 30966592425847^53*10000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4063938417 10000000000 30966592425847 100000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6720225283/10000000000 : ℝ), (-1630404607/10000000000 : ℝ), (-4063938417/10000000000 : ℝ)] ![(29801854861907/50000000000000 : ℝ), (1885939568947/20000000000000 : ℝ), (30966592425847/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6720225283/10000000000 : ℝ)|^69 ≤ (29801854861907/50000000000000 : ℝ)^53
        have hw : |(6720225283/10000000000 : ℝ)|=(6720225283/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1630404607/10000000000 : ℝ)|^69 ≤ (1885939568947/20000000000000 : ℝ)^53
        have hw : |(-1630404607/10000000000 : ℝ)|=(1630404607/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-4063938417/10000000000 : ℝ)|^69 ≤ (30966592425847/100000000000000 : ℝ)^53
        have hw : |(-4063938417/10000000000 : ℝ)|=(4063938417/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s3_s3_23 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (977430091/2000000000 : ℝ)*x 0 + (1102012307/2000000000 : ℝ)*x 1 + (114055681/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (977430091/2000000000 : ℝ)^69 ≤ (492148026373/1250000000000 : ℝ)^53 := by
    have hnat : (977430091 : ℕ)^69*1250000000000^53 ≤ 492148026373^53*2000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      977430091 2000000000 492148026373 1250000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1102012307/2000000000 : ℝ)^69 ≤ (11506811753401/25000000000000 : ℝ)^53 := by
    have hnat : (1102012307 : ℕ)^69*25000000000000^53 ≤ 11506811753401^53*2000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1102012307 2000000000 11506811753401 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (114055681/500000000 : ℝ)^69 ≤ (1825113856477/12500000000000 : ℝ)^53 := by
    have hnat : (114055681 : ℕ)^69*12500000000000^53 ≤ 1825113856477^53*500000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      114055681 500000000 1825113856477 12500000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(977430091/2000000000 : ℝ), (1102012307/2000000000 : ℝ), (114055681/500000000 : ℝ)] ![(492148026373/1250000000000 : ℝ), (11506811753401/25000000000000 : ℝ), (1825113856477/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(977430091/2000000000 : ℝ)|^69 ≤ (492148026373/1250000000000 : ℝ)^53
        have hw : |(977430091/2000000000 : ℝ)|=(977430091/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1102012307/2000000000 : ℝ)|^69 ≤ (11506811753401/25000000000000 : ℝ)^53
        have hw : |(1102012307/2000000000 : ℝ)|=(1102012307/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(114055681/500000000 : ℝ)|^69 ≤ (1825113856477/12500000000000 : ℝ)^53
        have hw : |(114055681/500000000 : ℝ)|=(114055681/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c308054_s3_s3_27 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3075113199/5000000000 : ℝ)*x 0 + (1168582747/2500000000 : ℝ)*x 1 + (-417779959/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3075113199/5000000000 : ℝ)^69 ≤ (13277005156697/25000000000000 : ℝ)^53 := by
    have hnat : (3075113199 : ℕ)^69*25000000000000^53 ≤ 13277005156697^53*5000000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3075113199 5000000000 13277005156697 25000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1168582747/2500000000 : ℝ)^69 ≤ (18577280275109/50000000000000 : ℝ)^53 := by
    have hnat : (1168582747 : ℕ)^69*50000000000000^53 ≤ 18577280275109^53*2500000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1168582747 2500000000 18577280275109 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (417779959/2500000000 : ℝ)^69 ≤ (4868709400117/50000000000000 : ℝ)^53 := by
    have hnat : (417779959 : ℕ)^69*50000000000000^53 ≤ 4868709400117^53*2500000000^69 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      417779959 2500000000 4868709400117 50000000000000 69 53 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (69/16 : ℝ)) 69 53 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3075113199/5000000000 : ℝ), (1168582747/2500000000 : ℝ), (-417779959/2500000000 : ℝ)] ![(13277005156697/25000000000000 : ℝ), (18577280275109/50000000000000 : ℝ), (4868709400117/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3075113199/5000000000 : ℝ)|^69 ≤ (13277005156697/25000000000000 : ℝ)^53
        have hw : |(3075113199/5000000000 : ℝ)|=(3075113199/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1168582747/2500000000 : ℝ)|^69 ≤ (18577280275109/50000000000000 : ℝ)^53
        have hw : |(1168582747/2500000000 : ℝ)|=(1168582747/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-417779959/2500000000 : ℝ)|^69 ≤ (4868709400117/50000000000000 : ℝ)^53
        have hw : |(-417779959/2500000000 : ℝ)|=(417779959/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c308054_s3 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (156711/100000 : ℝ) (11517/6250 : ℝ) (3861/5000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]])
    (hprev2 : (0 : ℝ) ≤ ((31263/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(31263/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(33131/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(33131/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-6607/12500 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-6607/12500 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((4239/10000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(4239/10000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(44379/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(44379/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-30167/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-30167/100000 : ℝ)*X 1 2) := by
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
  have order1 : 0 ≤ ((-1 : ℝ)*(X 0 2+X 2 2)) ∧ ((-1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((-1 : ℝ)*pair X 1 2) ∧ ((-1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (3861/5000 : ℝ)*P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (3861/5000 : ℝ)*P 2 ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((1 : ℝ)*(X 0 1+X 1 1)) ∧ ((1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((1 : ℝ)*pair X 2 1) ∧ ((1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base23 : ((1 : ℝ)*X 2 1+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 1).2]
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base49 : ((1 : ℝ)*X 0 2+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.1]
  have base50 : ((-1 : ℝ)*X 0 0+(-1 : ℝ)*X 0 2+(-1 : ℝ)*X 2 0+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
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
  rcases hprev2 with ⟨ratio_s2_0,ratio_s2_1,ratio_s2_2⟩
  have s3_pow0 : (31263/50000 : ℝ) ^ (17/4 : ℝ) ≤ (679559911362346903/5000000000000000000 : ℝ) := by
    have hpowers : (31263/50000 : ℝ)^17 ≤ (679559911362346903/5000000000000000000 : ℝ)^4 := by
      have hnat : (31263 : ℕ)^17*5000000000000000000^4 ≤ 679559911362346903^4*50000^17 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        31263 50000 679559911362346903 5000000000000000000 17 4 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (31263/50000 : ℝ)) (X := (679559911362346903/5000000000000000000 : ℝ)) (by norm_num) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s3_corner0a : (5679559911362346903/5000000000000000000 : ℝ) ≤ (10304389770935467/10000000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (5679559911362346903/5000000000000000000 : ℝ)^4 ≤ (10304389770935467/10000000000000000 : ℝ)^17 := by
      have hnat : (5679559911362346903 : ℕ)^4*10000000000000000^17 ≤ 10304389770935467^17*5000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5679559911362346903 5000000000000000000 10304389770935467 10000000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10304389770935467/10000000000000000 : ℝ)) (X := (5679559911362346903/5000000000000000000 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s3_corner0b : (3179559911362346903/2500000000000000000 : ℝ) ≤ (2116416094094963/2000000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (3179559911362346903/2500000000000000000 : ℝ)^4 ≤ (2116416094094963/2000000000000000 : ℝ)^17 := by
      have hnat : (3179559911362346903 : ℕ)^4*2000000000000000^17 ≤ 2116416094094963^17*2500000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3179559911362346903 2500000000000000000 2116416094094963 2000000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2116416094094963/2000000000000000 : ℝ)) (X := (3179559911362346903/2500000000000000000 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have major_s3_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(101463256978489/2084200000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(23140891628279/521050000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (17/4 : ℝ)) (rho := (31263/50000 : ℝ)) (alpha := (101463256978489/2084200000000000 : ℝ)) (beta := (23140891628279/521050000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s3_pow0,s3_corner0a]) (by linarith only [s3_pow0,s3_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (31263/50000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s2_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(101463256978489/2084200000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(23140891628279/521050000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s3_pow1 : (33131/50000 : ℝ) ^ (17/4 : ℝ) ≤ (17392991936694162801/100000000000000000000 : ℝ) := by
    have hpowers : (33131/50000 : ℝ)^17 ≤ (17392991936694162801/100000000000000000000 : ℝ)^4 := by
      have hnat : (33131 : ℕ)^17*100000000000000000000^4 ≤ 17392991936694162801^4*50000^17 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        33131 50000 17392991936694162801 100000000000000000000 17 4 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (33131/50000 : ℝ)) (X := (17392991936694162801/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s3_corner1a : (117392991936694162801/100000000000000000000 : ℝ) ≤ (10384519191273389/10000000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (117392991936694162801/100000000000000000000 : ℝ)^4 ≤ (10384519191273389/10000000000000000 : ℝ)^17 := by
      have hnat : (117392991936694162801 : ℕ)^4*10000000000000000^17 ≤ 10384519191273389^17*100000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        117392991936694162801 100000000000000000000 10384519191273389 10000000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10384519191273389/10000000000000000 : ℝ)) (X := (117392991936694162801/100000000000000000000 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s3_corner1b : (67392991936694162801/50000000000000000000 : ℝ) ≤ (10727651168207767/10000000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (67392991936694162801/50000000000000000000 : ℝ)^4 ≤ (10727651168207767/10000000000000000 : ℝ)^17 := by
      have hnat : (67392991936694162801 : ℕ)^4*10000000000000000^17 ≤ 10727651168207767^17*50000000000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        67392991936694162801 50000000000000000000 10727651168207767 10000000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10727651168207767/10000000000000000 : ℝ)) (X := (67392991936694162801/50000000000000000000 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have major_s3_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(384519191273389/6626200000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(171565988467189/3313100000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (17/4 : ℝ)) (rho := (33131/50000 : ℝ)) (alpha := (384519191273389/6626200000000000 : ℝ)) (beta := (171565988467189/3313100000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s3_pow1,s3_corner1a]) (by linarith only [s3_pow1,s3_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (33131/50000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s2_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(384519191273389/6626200000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(171565988467189/3313100000000000 : ℝ)*((-1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s3_pow2 : (6607/12500 : ℝ) ^ (17/4 : ℝ) ≤ (103985018798775861/1562500000000000000 : ℝ) := by
    have hpowers : (6607/12500 : ℝ)^17 ≤ (103985018798775861/1562500000000000000 : ℝ)^4 := by
      have hnat : (6607 : ℕ)^17*1562500000000000000^4 ≤ 103985018798775861^4*12500^17 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        6607 12500 103985018798775861 1562500000000000000 17 4 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (6607/12500 : ℝ)) (X := (103985018798775861/1562500000000000000 : ℝ)) (by norm_num) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s3_corner2a : (1666485018798775861/1562500000000000000 : ℝ) ≤ (10152753825811071/10000000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (1666485018798775861/1562500000000000000 : ℝ)^4 ≤ (10152753825811071/10000000000000000 : ℝ)^17 := by
      have hnat : (1666485018798775861 : ℕ)^4*10000000000000000^17 ≤ 10152753825811071^17*1562500000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1666485018798775861 1562500000000000000 10152753825811071 10000000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10152753825811071/10000000000000000 : ℝ)) (X := (1666485018798775861/1562500000000000000 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have s3_corner2b : (885235018798775861/781250000000000000 : ℝ) ≤ (2059676754236921/2000000000000000 : ℝ) ^ (17/4 : ℝ) := by
    have hpowers : (885235018798775861/781250000000000000 : ℝ)^4 ≤ (2059676754236921/2000000000000000 : ℝ)^17 := by
      have hnat : (885235018798775861 : ℕ)^4*2000000000000000^17 ≤ 2059676754236921^17*781250000000000000^4 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        885235018798775861 781250000000000000 2059676754236921 2000000000000000 4 17 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2059676754236921/2000000000000000 : ℝ)) (X := (885235018798775861/781250000000000000 : ℝ)) (by norm_num) 17 4 (by norm_num) hpowers
    exact h
  have major_s3_2 : P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2))+(152753825811071/5285600000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(72814972686767/2642800000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (17/4 : ℝ)) (rho := (6607/12500 : ℝ)) (alpha := (152753825811071/5285600000000000 : ℝ)) (beta := (72814972686767/2642800000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s3_pow2,s3_corner2a]) (by linarith only [s3_pow2,s3_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (6607/12500 : ℝ)*((-1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s2_2])
    change lpNorm p (pair X 2) ≤ ((-1 : ℝ)*pair X 2 2)+(152753825811071/5285600000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(72814972686767/2642800000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s3_0 : ((-247380919/2000000000 : ℝ)*X 0 0+(225539123/500000000 : ℝ)*X 0 1+(-3288156173/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s3_s3_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_1 : ((1120335391/2000000000 : ℝ)*X 1 0+(-299458057/1250000000 : ℝ)*X 1 1+(-939824469/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s3_s3_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_2 : ((2631685447/5000000000 : ℝ)*X 2 0+(2606984963/5000000000 : ℝ)*X 2 1+(2184804317/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s3_s3_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_7 : ((-98579127/1000000000 : ℝ)*X 0 0+(3893589311/10000000000 : ℝ)*X 0 1+(-7251865623/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s3_s3_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_8 : ((5193624157/10000000000 : ℝ)*X 1 0+(-1352471269/10000000000 : ℝ)*X 1 1+(-1174199467/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s3_s3_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_9 : ((1183513437/2500000000 : ℝ)*X 2 0+(1615365419/2500000000 : ℝ)*X 2 1+(1091539703/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s3_s3_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_13 : ((2451755721/5000000000 : ℝ)*X 0 0+(198617869/312500000 : ℝ)*X 0 1+(-251384381/2500000000 : ℝ)*X 0 2+(2451755721/5000000000 : ℝ)*X 1 0+(198617869/312500000 : ℝ)*X 1 1+(-251384381/2500000000 : ℝ)*X 1 2+(2451755721/5000000000 : ℝ)*X 2 0+(198617869/312500000 : ℝ)*X 2 1+(-251384381/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s3_s3_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_14 : ((-82986001/2000000000 : ℝ)*X 0 0+(33854519/78125000 : ℝ)*X 0 1+(-7161305821/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s3_s3_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_15 : ((191428763/400000000 : ℝ)*X 1 0+(-378077243/2000000000 : ℝ)*X 1 1+(-5894907489/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s3_s3_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_16 : ((6526827331/10000000000 : ℝ)*X 2 0+(4677342951/10000000000 : ℝ)*X 2 1+(1067629591/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s3_s3_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_20 : ((1262637023/2000000000 : ℝ)*X 0 0+(4826208147/10000000000 : ℝ)*X 0 1+(-1198811771/10000000000 : ℝ)*X 0 2+(1262637023/2000000000 : ℝ)*X 1 0+(4826208147/10000000000 : ℝ)*X 1 1+(-1198811771/10000000000 : ℝ)*X 1 2+(1262637023/2000000000 : ℝ)*X 2 0+(4826208147/10000000000 : ℝ)*X 2 1+(-1198811771/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s3_s3_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_21 : ((-19645153/1000000000 : ℝ)*X 0 0+(83670441/156250000 : ℝ)*X 0 1+(-790314467/1250000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s3_s3_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_22 : ((6720225283/10000000000 : ℝ)*X 1 0+(-1630404607/10000000000 : ℝ)*X 1 1+(-4063938417/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s3_s3_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_23 : ((977430091/2000000000 : ℝ)*X 2 0+(1102012307/2000000000 : ℝ)*X 2 1+(114055681/500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s3_s3_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_27 : ((3075113199/5000000000 : ℝ)*X 0 0+(1168582747/2500000000 : ℝ)*X 0 1+(-417779959/2500000000 : ℝ)*X 0 2+(3075113199/5000000000 : ℝ)*X 1 0+(1168582747/2500000000 : ℝ)*X 1 1+(-417779959/2500000000 : ℝ)*X 1 2+(3075113199/5000000000 : ℝ)*X 2 0+(1168582747/2500000000 : ℝ)*X 2 1+(-417779959/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c308054_s3_s3_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s3_0 : (0 : ℝ) ≤ ((4239/10000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(4239/10000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (3852046147541471410610322916431/456224120731400000000000000000000000 : ℝ) := by norm_num
    linear_combination (2998717/1000000000000 : ℝ)*(base23) + (387825414279/1000000000000 : ℝ)*(base39) + (2335811/1000000000000 : ℝ)*(base50) + (38721707821/100000000000 : ℝ)*(base60) + (2110907474037/500000000000 : ℝ)*(major_s3_0) + (2110907474037/500000000000 : ℝ)*(major_s3_1) + (2110907474037/500000000000 : ℝ)*(major_s3_2) + (1149916548813/200000000000 : ℝ)*(sp_s3_7) + (5749531938183/1000000000000 : ℝ)*(sp_s3_8) + (1149914751853/200000000000 : ℝ)*(sp_s3_9) + (84187910949/31250000000 : ℝ)*(sp_s3_13) + (31187267/1000000000000 : ℝ)*(sp_s3_14) + (81993149/1000000000000 : ℝ)*(sp_s3_15) + (37173349/1000000000000 : ℝ)*(sp_s3_23) + (84187910949/31250000000 : ℝ)*(f.failure) + (1437403482833/250000000000 : ℝ)*(f.sum) + (11641722504839176061/87558606800000000000000000000000 : ℝ)*base63 + (313847135185959/1321400000000000000000000000 : ℝ)*base65 + (724530175027223/1656550000000000000000000000 : ℝ)*base66 + (1445974423218267/2642800000000000000000000000 : ℝ)*base69 + (879408922216229381/13770309400000000000000000000000 : ℝ)*base71 + (675801999891/130262500000000000000000000 : ℝ)*base72 + (1749266005402383/3313100000000000000000000000 : ℝ)*base75 + (1133357954612303/1042100000000000000000000000 : ℝ)*base77 + (54367811709037777/4315726887500000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base84 + (2511/3125000000000000 : ℝ)*base86 + (2511/3125000000000000 : ℝ)*base88 + (2511/3125000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s3_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(44379/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(44379/100000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (778478459247423983306271046011/182489648292560000000000000000000000 : ℝ) := by norm_num
    linear_combination (163181871441/500000000000 : ℝ)*(base39) + (205851/200000000000 : ℝ)*(base49) + (110028592431/1000000000000 : ℝ)*(base60) + (4278954176879/1000000000000 : ℝ)*(major_s3_0) + (4278954176879/1000000000000 : ℝ)*(major_s3_1) + (4278954176879/1000000000000 : ℝ)*(major_s3_2) + (5438909/250000000000 : ℝ)*(sp_s3_0) + (7147013/250000000000 : ℝ)*(sp_s3_8) + (728426163531/125000000000 : ℝ)*(sp_s3_14) + (1165480732607/200000000000 : ℝ)*(sp_s3_15) + (364214515693/62500000000 : ℝ)*(sp_s3_16) + (2730400310547/1000000000000 : ℝ)*(sp_s3_20) + (296801/250000000000 : ℝ)*(sp_s3_21) + (37185079/500000000000 : ℝ)*(sp_s3_27) + (546094936141/200000000000 : ℝ)*(f.failure) + (364214515693/62500000000 : ℝ)*(f.sum) + (29913100095623664193/175117213600000000000000000000000 : ℝ)*base62 + (1674351998233207/2642800000000000000000000000 : ℝ)*base64 + (3620689902576099/3313100000000000000000000000 : ℝ)*base67 + (1558539736760271/5285600000000000000000000000 : ℝ)*base68 + (2845024426523937913/27540618800000000000000000000000 : ℝ)*base70 + (73683180984041/521050000000000000000000000 : ℝ)*base73 + (5256540554729609/6626200000000000000000000000 : ℝ)*base74 + (1479037250196589/2084200000000000000000000000 : ℝ)*base76 + (11304579613811766661/34525815100000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base82 + (12251/20000000000000000 : ℝ)*base87 + (12251/20000000000000000 : ℝ)*base89 + (12251/20000000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s3_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-30167/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-30167/100000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (11923746929889296139139345591611/912448241462800000000000000000000000 : ℝ) := by norm_num
    linear_combination (75831427361/100000000000 : ℝ)*(base39) + (5316513/1000000000000 : ℝ)*(base40) + (3587160527987/1000000000000 : ℝ)*(major_s3_0) + (3587160527987/1000000000000 : ℝ)*(major_s3_1) + (3587160527987/1000000000000 : ℝ)*(major_s3_2) + (812541/31250000000 : ℝ)*(sp_s3_0) + (9171467/1000000000000 : ℝ)*(sp_s3_1) + (109128789/1000000000000 : ℝ)*(sp_s3_2) + (7698213/125000000000 : ℝ)*(sp_s3_9) + (149995489/1000000000000 : ℝ)*(sp_s3_20) + (2442630756251/500000000000 : ℝ)*(sp_s3_21) + (2442639171173/500000000000 : ℝ)*(sp_s3_22) + (4885116799321/1000000000000 : ℝ)*(sp_s3_23) + (2288879190711/1000000000000 : ℝ)*(sp_s3_27) + (2289029186201/1000000000000 : ℝ)*(f.failure) + (2442643756907/500000000000 : ℝ)*(f.sum) + (69270357011483235011/175117213600000000000000000000000 : ℝ)*base63 + (649762478342709/2642800000000000000000000000 : ℝ)*base65 + (74464596119453/3313100000000000000000000000 : ℝ)*base66 + (4923510713911117/5285600000000000000000000000 : ℝ)*base69 + (138599308210207949/27540618800000000000000000000000 : ℝ)*base70 + (283800296646367/521050000000000000000000000 : ℝ)*base72 + (2312417514645823/6626200000000000000000000000 : ℝ)*base75 + (237680740425963/2084200000000000000000000000 : ℝ)*base77 + (7757288514496294177/34525815100000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base82 + (44911/100000000000000000 : ℝ)*base87 + (44911/100000000000000000 : ℝ)*base89 + (44911/100000000000000000 : ℝ)*base91 + (1/1000000000000 : ℝ)*base92 + hcertificate_margin
  exact ⟨ratio_s3_0,ratio_s3_1,ratio_s3_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (156711/100000 : ℝ) (11517/6250 : ℝ) (3861/5000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]])
    (hprev2 : (0 : ℝ) ≤ ((31263/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(31263/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(33131/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(33131/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-6607/12500 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-6607/12500 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((4239/10000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(4239/10000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(44379/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(44379/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-30167/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-30167/100000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c308054_s3 p hpa hpb X hX hprev2

#print axioms solution

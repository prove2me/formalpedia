-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p028_b025
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T02:21:24.997676+00:00
-- url     : https://prove2.me/submissions/a9443cc1-4d5e-4481-b873-e65cc6e2c992

import Theorems.hex_cc.hex_0e.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c328053_s0
import Theorems.hex_b1.hex_2d.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c328053_s1
import Theorems.hex_00.hex_70.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c328053_s2
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Theorems.hex_88.hex_dc.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c328054_s0
import Theorems.hex_a8.hex_75.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c328054_s1
import Theorems.hex_bb.hex_18.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c328054_s2
import Theorems.hex_06.hex_37.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c328055_s0
import Theorems.hex_be.hex_62.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c328055_s1
import Theorems.hex_d0.hex_12.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c328055_s2
import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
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
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c328053 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (8679/4000 : ℝ) (80697/50000 : ℝ) (82433/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]]) : False := by
  have h0 := collision_c328053_s0 p hpa hpb X hX
  have h1 := collision_c328053_s1 p hpa hpb X hX h0
  exact collision_c328053_s2 p hpa hpb X hX h1

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c328054 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (8679/4000 : ℝ) (80697/50000 : ℝ) (82433/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]]) : False := by
  have h0 := collision_c328054_s0 p hpa hpb X hX
  have h1 := collision_c328054_s1 p hpa hpb X hX h0
  exact collision_c328054_s2 p hpa hpb X hX h1

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c328055 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (8679/4000 : ℝ) (80697/50000 : ℝ) (82433/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]]) : False := by
  have h0 := collision_c328055_s0 p hpa hpb X hX
  have h1 := collision_c328055_s1 p hpa hpb X hX h0
  exact collision_c328055_s2 p hpa hpb X hX h1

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
theorem collision_support_c328052_s0_0 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-587140757/10000000000 : ℝ)*x 0 + (669303391/2000000000 : ℝ)*x 1 + (-7450537403/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (587140757/10000000000 : ℝ)^93 ≤ (3257590259363/100000000000000 : ℝ)^77 := by
    have hnat : (587140757 : ℕ)^93*100000000000000^77 ≤ 3257590259363^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      587140757 10000000000 3257590259363 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (669303391/2000000000 : ℝ)^93 ≤ (52063960857/195312500000 : ℝ)^77 := by
    have hnat : (669303391 : ℕ)^93*195312500000^77 ≤ 52063960857^77*2000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      669303391 2000000000 52063960857 195312500000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (7450537403/10000000000 : ℝ)^93 ≤ (70085661758357/100000000000000 : ℝ)^77 := by
    have hnat : (7450537403 : ℕ)^93*100000000000000^77 ≤ 70085661758357^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7450537403 10000000000 70085661758357 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-587140757/10000000000 : ℝ), (669303391/2000000000 : ℝ), (-7450537403/10000000000 : ℝ)] ![(3257590259363/100000000000000 : ℝ), (52063960857/195312500000 : ℝ), (70085661758357/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-587140757/10000000000 : ℝ)|^93 ≤ (3257590259363/100000000000000 : ℝ)^77
        have hw : |(-587140757/10000000000 : ℝ)|=(587140757/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(669303391/2000000000 : ℝ)|^93 ≤ (52063960857/195312500000 : ℝ)^77
        have hw : |(669303391/2000000000 : ℝ)|=(669303391/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-7450537403/10000000000 : ℝ)|^93 ≤ (70085661758357/100000000000000 : ℝ)^77
        have hw : |(-7450537403/10000000000 : ℝ)|=(7450537403/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328052_s0_1 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1233012587/2500000000 : ℝ)*x 0 + (-543168533/2500000000 : ℝ)*x 1 + (-967429127/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1233012587/2500000000 : ℝ)^93 ≤ (42583466101353/100000000000000 : ℝ)^77 := by
    have hnat : (1233012587 : ℕ)^93*100000000000000^77 ≤ 42583466101353^77*2500000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1233012587 2500000000 42583466101353 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (543168533/2500000000 : ℝ)^93 ≤ (3955189035777/25000000000000 : ℝ)^77 := by
    have hnat : (543168533 : ℕ)^93*25000000000000^77 ≤ 3955189035777^77*2500000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      543168533 2500000000 3955189035777 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (967429127/2000000000 : ℝ)^93 ≤ (10398944436307/25000000000000 : ℝ)^77 := by
    have hnat : (967429127 : ℕ)^93*25000000000000^77 ≤ 10398944436307^77*2000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      967429127 2000000000 10398944436307 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1233012587/2500000000 : ℝ), (-543168533/2500000000 : ℝ), (-967429127/2000000000 : ℝ)] ![(42583466101353/100000000000000 : ℝ), (3955189035777/25000000000000 : ℝ), (10398944436307/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1233012587/2500000000 : ℝ)|^93 ≤ (42583466101353/100000000000000 : ℝ)^77
        have hw : |(1233012587/2500000000 : ℝ)|=(1233012587/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-543168533/2500000000 : ℝ)|^93 ≤ (3955189035777/25000000000000 : ℝ)^77
        have hw : |(-543168533/2500000000 : ℝ)|=(543168533/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-967429127/2000000000 : ℝ)|^93 ≤ (10398944436307/25000000000000 : ℝ)^77
        have hw : |(-967429127/2000000000 : ℝ)|=(967429127/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328052_s0_2 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4932050327/10000000000 : ℝ)*x 0 + (96301553/156250000 : ℝ)*x 1 + (339377863/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4932050327/10000000000 : ℝ)^93 ≤ (42583465882363/100000000000000 : ℝ)^77 := by
    have hnat : (4932050327 : ℕ)^93*100000000000000^77 ≤ 42583465882363^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4932050327 10000000000 42583465882363 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (96301553/156250000 : ℝ)^93 ≤ (13934073841949/25000000000000 : ℝ)^77 := by
    have hnat : (96301553 : ℕ)^93*25000000000000^77 ≤ 13934073841949^77*156250000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      96301553 156250000 13934073841949 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (339377863/10000000000 : ℝ)^93 ≤ (336047747779/20000000000000 : ℝ)^77 := by
    have hnat : (339377863 : ℕ)^93*20000000000000^77 ≤ 336047747779^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      339377863 10000000000 336047747779 20000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4932050327/10000000000 : ℝ), (96301553/156250000 : ℝ), (339377863/10000000000 : ℝ)] ![(42583465882363/100000000000000 : ℝ), (13934073841949/25000000000000 : ℝ), (336047747779/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4932050327/10000000000 : ℝ)|^93 ≤ (42583465882363/100000000000000 : ℝ)^77
        have hw : |(4932050327/10000000000 : ℝ)|=(4932050327/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(96301553/156250000 : ℝ)|^93 ≤ (13934073841949/25000000000000 : ℝ)^77
        have hw : |(96301553/156250000 : ℝ)|=(96301553/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(339377863/10000000000 : ℝ)|^93 ≤ (336047747779/20000000000000 : ℝ)^77
        have hw : |(339377863/10000000000 : ℝ)|=(339377863/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328052_s0_7 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-1255745871/10000000000 : ℝ)*x 0 + (1216039357/10000000000 : ℝ)*x 1 + (-1731015393/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1255745871/10000000000 : ℝ)^93 ≤ (509965249713/6250000000000 : ℝ)^77 := by
    have hnat : (1255745871 : ℕ)^93*6250000000000^77 ≤ 509965249713^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1255745871 10000000000 509965249713 6250000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1216039357/10000000000 : ℝ)^93 ≤ (3924432678639/50000000000000 : ℝ)^77 := by
    have hnat : (1216039357 : ℕ)^93*50000000000000^77 ≤ 3924432678639^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1216039357 10000000000 3924432678639 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1731015393/2000000000 : ℝ)^93 ≤ (41995845318621/50000000000000 : ℝ)^77 := by
    have hnat : (1731015393 : ℕ)^93*50000000000000^77 ≤ 41995845318621^77*2000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1731015393 2000000000 41995845318621 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1255745871/10000000000 : ℝ), (1216039357/10000000000 : ℝ), (-1731015393/2000000000 : ℝ)] ![(509965249713/6250000000000 : ℝ), (3924432678639/50000000000000 : ℝ), (41995845318621/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1255745871/10000000000 : ℝ)|^93 ≤ (509965249713/6250000000000 : ℝ)^77
        have hw : |(-1255745871/10000000000 : ℝ)|=(1255745871/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1216039357/10000000000 : ℝ)|^93 ≤ (3924432678639/50000000000000 : ℝ)^77
        have hw : |(1216039357/10000000000 : ℝ)|=(1216039357/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1731015393/2000000000 : ℝ)|^93 ≤ (41995845318621/50000000000000 : ℝ)^77
        have hw : |(-1731015393/2000000000 : ℝ)|=(1731015393/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328052_s0_8 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1546470503/5000000000 : ℝ)*x 0 + (-592608307/5000000000 : ℝ)*x 1 + (-7280111439/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1546470503/5000000000 : ℝ)^93 ≤ (24236775139891/100000000000000 : ℝ)^77 := by
    have hnat : (1546470503 : ℕ)^93*100000000000000^77 ≤ 24236775139891^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1546470503 5000000000 24236775139891 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (592608307/5000000000 : ℝ)^93 ≤ (3804609785509/50000000000000 : ℝ)^77 := by
    have hnat : (592608307 : ℕ)^93*50000000000000^77 ≤ 3804609785509^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      592608307 5000000000 3804609785509 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (7280111439/10000000000 : ℝ)^93 ≤ (17038501319487/25000000000000 : ℝ)^77 := by
    have hnat : (7280111439 : ℕ)^93*25000000000000^77 ≤ 17038501319487^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7280111439 10000000000 17038501319487 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1546470503/5000000000 : ℝ), (-592608307/5000000000 : ℝ), (-7280111439/10000000000 : ℝ)] ![(24236775139891/100000000000000 : ℝ), (3804609785509/50000000000000 : ℝ), (17038501319487/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1546470503/5000000000 : ℝ)|^93 ≤ (24236775139891/100000000000000 : ℝ)^77
        have hw : |(1546470503/5000000000 : ℝ)|=(1546470503/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-592608307/5000000000 : ℝ)|^93 ≤ (3804609785509/50000000000000 : ℝ)^77
        have hw : |(-592608307/5000000000 : ℝ)|=(592608307/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-7280111439/10000000000 : ℝ)|^93 ≤ (17038501319487/25000000000000 : ℝ)^77
        have hw : |(-7280111439/10000000000 : ℝ)|=(7280111439/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328052_s0_9 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3092934107/10000000000 : ℝ)*x 0 + (3944420067/5000000000 : ℝ)*x 1 + (158107831/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3092934107/10000000000 : ℝ)^93 ≤ (1211835492233/5000000000000 : ℝ)^77 := by
    have hnat : (3092934107 : ℕ)^93*5000000000000^77 ≤ 1211835492233^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3092934107 10000000000 1211835492233 5000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3944420067/5000000000 : ℝ)^93 ≤ (75095392473307/100000000000000 : ℝ)^77 := by
    have hnat : (3944420067 : ℕ)^93*100000000000000^77 ≤ 75095392473307^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3944420067 5000000000 75095392473307 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (158107831/10000000000 : ℝ)^93 ≤ (166974417159/25000000000000 : ℝ)^77 := by
    have hnat : (158107831 : ℕ)^93*25000000000000^77 ≤ 166974417159^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      158107831 10000000000 166974417159 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3092934107/10000000000 : ℝ), (3944420067/5000000000 : ℝ), (158107831/10000000000 : ℝ)] ![(1211835492233/5000000000000 : ℝ), (75095392473307/100000000000000 : ℝ), (166974417159/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3092934107/10000000000 : ℝ)|^93 ≤ (1211835492233/5000000000000 : ℝ)^77
        have hw : |(3092934107/10000000000 : ℝ)|=(3092934107/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3944420067/5000000000 : ℝ)|^93 ≤ (75095392473307/100000000000000 : ℝ)^77
        have hw : |(3944420067/5000000000 : ℝ)|=(3944420067/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(158107831/10000000000 : ℝ)|^93 ≤ (166974417159/25000000000000 : ℝ)^77
        have hw : |(158107831/10000000000 : ℝ)|=(158107831/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328052_s0_13 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (401348347/1000000000 : ℝ)*x 0 + (3548889033/5000000000 : ℝ)*x 1 + (-41208391/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (401348347/1000000000 : ℝ)^93 ≤ (16599933019107/50000000000000 : ℝ)^77 := by
    have hnat : (401348347 : ℕ)^93*50000000000000^77 ≤ 16599933019107^77*1000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      401348347 1000000000 16599933019107 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3548889033/5000000000 : ℝ)^93 ≤ (66097770939621/100000000000000 : ℝ)^77 := by
    have hnat : (3548889033 : ℕ)^93*100000000000000^77 ≤ 66097770939621^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3548889033 5000000000 66097770939621 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (41208391/2500000000 : ℝ)^93 ≤ (702363004531/100000000000000 : ℝ)^77 := by
    have hnat : (41208391 : ℕ)^93*100000000000000^77 ≤ 702363004531^77*2500000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      41208391 2500000000 702363004531 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(401348347/1000000000 : ℝ), (3548889033/5000000000 : ℝ), (-41208391/2500000000 : ℝ)] ![(16599933019107/50000000000000 : ℝ), (66097770939621/100000000000000 : ℝ), (702363004531/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(401348347/1000000000 : ℝ)|^93 ≤ (16599933019107/50000000000000 : ℝ)^77
        have hw : |(401348347/1000000000 : ℝ)|=(401348347/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3548889033/5000000000 : ℝ)|^93 ≤ (66097770939621/100000000000000 : ℝ)^77
        have hw : |(3548889033/5000000000 : ℝ)|=(3548889033/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-41208391/2500000000 : ℝ)|^93 ≤ (702363004531/100000000000000 : ℝ)^77
        have hw : |(-41208391/2500000000 : ℝ)|=(41208391/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328052_s0_14 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-37234403/2000000000 : ℝ)*x 0 + (70264661/400000000 : ℝ)*x 1 + (-8906545201/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (37234403/2000000000 : ℝ)^93 ≤ (203402413273/25000000000000 : ℝ)^77 := by
    have hnat : (37234403 : ℕ)^93*25000000000000^77 ≤ 203402413273^77*2000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      37234403 2000000000 203402413273 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (70264661/400000000 : ℝ)^93 ≤ (3059614647539/25000000000000 : ℝ)^77 := by
    have hnat : (70264661 : ℕ)^93*25000000000000^77 ≤ 3059614647539^77*400000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      70264661 400000000 3059614647539 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (8906545201/10000000000 : ℝ)^93 ≤ (86947931748851/100000000000000 : ℝ)^77 := by
    have hnat : (8906545201 : ℕ)^93*100000000000000^77 ≤ 86947931748851^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      8906545201 10000000000 86947931748851 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-37234403/2000000000 : ℝ), (70264661/400000000 : ℝ), (-8906545201/10000000000 : ℝ)] ![(203402413273/25000000000000 : ℝ), (3059614647539/25000000000000 : ℝ), (86947931748851/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-37234403/2000000000 : ℝ)|^93 ≤ (203402413273/25000000000000 : ℝ)^77
        have hw : |(-37234403/2000000000 : ℝ)|=(37234403/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(70264661/400000000 : ℝ)|^93 ≤ (3059614647539/25000000000000 : ℝ)^77
        have hw : |(70264661/400000000 : ℝ)|=(70264661/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-8906545201/10000000000 : ℝ)|^93 ≤ (86947931748851/100000000000000 : ℝ)^77
        have hw : |(-8906545201/10000000000 : ℝ)|=(8906545201/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328052_s0_15 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (341305749/2000000000 : ℝ)*x 0 + (-1186372681/5000000000 : ℝ)*x 1 + (-1873614769/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (341305749/2000000000 : ℝ)^93 ≤ (5909119919089/50000000000000 : ℝ)^77 := by
    have hnat : (341305749 : ℕ)^93*50000000000000^77 ≤ 5909119919089^77*2000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      341305749 2000000000 5909119919089 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1186372681/5000000000 : ℝ)^93 ≤ (1099798705437/6250000000000 : ℝ)^77 := by
    have hnat : (1186372681 : ℕ)^93*6250000000000^77 ≤ 1099798705437^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1186372681 5000000000 1099798705437 6250000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1873614769/2500000000 : ℝ)^93 ≤ (4411561303601/6250000000000 : ℝ)^77 := by
    have hnat : (1873614769 : ℕ)^93*6250000000000^77 ≤ 4411561303601^77*2500000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1873614769 2500000000 4411561303601 6250000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(341305749/2000000000 : ℝ), (-1186372681/5000000000 : ℝ), (-1873614769/2500000000 : ℝ)] ![(5909119919089/50000000000000 : ℝ), (1099798705437/6250000000000 : ℝ), (4411561303601/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(341305749/2000000000 : ℝ)|^93 ≤ (5909119919089/50000000000000 : ℝ)^77
        have hw : |(341305749/2000000000 : ℝ)|=(341305749/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1186372681/5000000000 : ℝ)|^93 ≤ (1099798705437/6250000000000 : ℝ)^77
        have hw : |(-1186372681/5000000000 : ℝ)|=(1186372681/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1873614769/2500000000 : ℝ)|^93 ≤ (4411561303601/6250000000000 : ℝ)^77
        have hw : |(-1873614769/2500000000 : ℝ)|=(1873614769/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328052_s0_16 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (7176102387/10000000000 : ℝ)*x 0 + (3874181977/10000000000 : ℝ)*x 1 + (258085379/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (7176102387/10000000000 : ℝ)^93 ≤ (16744933020169/25000000000000 : ℝ)^77 := by
    have hnat : (7176102387 : ℕ)^93*25000000000000^77 ≤ 16744933020169^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7176102387 10000000000 16744933020169 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3874181977/10000000000 : ℝ)^93 ≤ (31813176343861/100000000000000 : ℝ)^77 := by
    have hnat : (3874181977 : ℕ)^93*100000000000000^77 ≤ 31813176343861^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3874181977 10000000000 31813176343861 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (258085379/10000000000 : ℝ)^93 ≤ (603545778717/50000000000000 : ℝ)^77 := by
    have hnat : (258085379 : ℕ)^93*50000000000000^77 ≤ 603545778717^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      258085379 10000000000 603545778717 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(7176102387/10000000000 : ℝ), (3874181977/10000000000 : ℝ), (258085379/10000000000 : ℝ)] ![(16744933020169/25000000000000 : ℝ), (31813176343861/100000000000000 : ℝ), (603545778717/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(7176102387/10000000000 : ℝ)|^93 ≤ (16744933020169/25000000000000 : ℝ)^77
        have hw : |(7176102387/10000000000 : ℝ)|=(7176102387/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3874181977/10000000000 : ℝ)|^93 ≤ (31813176343861/100000000000000 : ℝ)^77
        have hw : |(3874181977/10000000000 : ℝ)|=(3874181977/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(258085379/10000000000 : ℝ)|^93 ≤ (603545778717/50000000000000 : ℝ)^77
        have hw : |(258085379/10000000000 : ℝ)|=(258085379/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328052_s0_20 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (515813611/625000000 : ℝ)*x 0 + (643502207/2500000000 : ℝ)*x 1 + (-16961923/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (515813611/625000000 : ℝ)^93 ≤ (9912782541819/12500000000000 : ℝ)^77 := by
    have hnat : (515813611 : ℕ)^93*12500000000000^77 ≤ 9912782541819^77*625000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      515813611 625000000 9912782541819 12500000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (643502207/2500000000 : ℝ)^93 ≤ (1213443072693/6250000000000 : ℝ)^77 := by
    have hnat : (643502207 : ℕ)^93*6250000000000^77 ≤ 1213443072693^77*2500000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      643502207 2500000000 1213443072693 6250000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (16961923/625000000 : ℝ)^93 ≤ (1282650489771/100000000000000 : ℝ)^77 := by
    have hnat : (16961923 : ℕ)^93*100000000000000^77 ≤ 1282650489771^77*625000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      16961923 625000000 1282650489771 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(515813611/625000000 : ℝ), (643502207/2500000000 : ℝ), (-16961923/625000000 : ℝ)] ![(9912782541819/12500000000000 : ℝ), (1213443072693/6250000000000 : ℝ), (1282650489771/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(515813611/625000000 : ℝ)|^93 ≤ (9912782541819/12500000000000 : ℝ)^77
        have hw : |(515813611/625000000 : ℝ)|=(515813611/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(643502207/2500000000 : ℝ)|^93 ≤ (1213443072693/6250000000000 : ℝ)^77
        have hw : |(643502207/2500000000 : ℝ)|=(643502207/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-16961923/625000000 : ℝ)|^93 ≤ (1282650489771/100000000000000 : ℝ)^77
        have hw : |(-16961923/625000000 : ℝ)|=(16961923/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328052_s0_21 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-3335091/5000000000 : ℝ)*x 0 + (934739899/2000000000 : ℝ)*x 1 + (-3279253293/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3335091/5000000000 : ℝ)^93 ≤ (14595475283/100000000000000 : ℝ)^77 := by
    have hnat : (3335091 : ℕ)^93*100000000000000^77 ≤ 14595475283^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3335091 5000000000 14595475283 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (934739899/2000000000 : ℝ)^93 ≤ (19952112029121/50000000000000 : ℝ)^77 := by
    have hnat : (934739899 : ℕ)^93*50000000000000^77 ≤ 19952112029121^77*2000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      934739899 2000000000 19952112029121 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3279253293/5000000000 : ℝ)^93 ≤ (30040590228533/50000000000000 : ℝ)^77 := by
    have hnat : (3279253293 : ℕ)^93*50000000000000^77 ≤ 30040590228533^77*5000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3279253293 5000000000 30040590228533 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-3335091/5000000000 : ℝ), (934739899/2000000000 : ℝ), (-3279253293/5000000000 : ℝ)] ![(14595475283/100000000000000 : ℝ), (19952112029121/50000000000000 : ℝ), (30040590228533/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-3335091/5000000000 : ℝ)|^93 ≤ (14595475283/100000000000000 : ℝ)^77
        have hw : |(-3335091/5000000000 : ℝ)|=(3335091/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(934739899/2000000000 : ℝ)|^93 ≤ (19952112029121/50000000000000 : ℝ)^77
        have hw : |(934739899/2000000000 : ℝ)|=(934739899/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-3279253293/5000000000 : ℝ)|^93 ≤ (30040590228533/50000000000000 : ℝ)^77
        have hw : |(-3279253293/5000000000 : ℝ)|=(3279253293/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328052_s0_22 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (52763/78125 : ℝ)*x 0 + (-2086634547/10000000000 : ℝ)*x 1 + (-2928131437/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (52763/78125 : ℝ)^93 ≤ (62247093305687/100000000000000 : ℝ)^77 := by
    have hnat : (52763 : ℕ)^93*100000000000000^77 ≤ 62247093305687^77*78125^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      52763 78125 62247093305687 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2086634547/10000000000 : ℝ)^93 ≤ (15067203605339/100000000000000 : ℝ)^77 := by
    have hnat : (2086634547 : ℕ)^93*100000000000000^77 ≤ 15067203605339^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2086634547 10000000000 15067203605339 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2928131437/10000000000 : ℝ)^93 ≤ (22685703082977/100000000000000 : ℝ)^77 := by
    have hnat : (2928131437 : ℕ)^93*100000000000000^77 ≤ 22685703082977^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2928131437 10000000000 22685703082977 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(52763/78125 : ℝ), (-2086634547/10000000000 : ℝ), (-2928131437/10000000000 : ℝ)] ![(62247093305687/100000000000000 : ℝ), (15067203605339/100000000000000 : ℝ), (22685703082977/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(52763/78125 : ℝ)|^93 ≤ (62247093305687/100000000000000 : ℝ)^77
        have hw : |(52763/78125 : ℝ)|=(52763/78125 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2086634547/10000000000 : ℝ)|^93 ≤ (15067203605339/100000000000000 : ℝ)^77
        have hw : |(-2086634547/10000000000 : ℝ)|=(2086634547/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2928131437/10000000000 : ℝ)|^93 ≤ (22685703082977/100000000000000 : ℝ)^77
        have hw : |(-2928131437/10000000000 : ℝ)|=(2928131437/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328052_s0_23 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2250475973/10000000000 : ℝ)*x 0 + (7703300839/10000000000 : ℝ)*x 1 + (1550395751/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2250475973/10000000000 : ℝ)^93 ≤ (2063441007127/12500000000000 : ℝ)^77 := by
    have hnat : (2250475973 : ℕ)^93*12500000000000^77 ≤ 2063441007127^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2250475973 10000000000 2063441007127 12500000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (7703300839/10000000000 : ℝ)^93 ≤ (72967454018039/100000000000000 : ℝ)^77 := by
    have hnat : (7703300839 : ℕ)^93*100000000000000^77 ≤ 72967454018039^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7703300839 10000000000 72967454018039 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1550395751/10000000000 : ℝ)^93 ≤ (2631254478311/25000000000000 : ℝ)^77 := by
    have hnat : (1550395751 : ℕ)^93*25000000000000^77 ≤ 2631254478311^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1550395751 10000000000 2631254478311 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2250475973/10000000000 : ℝ), (7703300839/10000000000 : ℝ), (1550395751/10000000000 : ℝ)] ![(2063441007127/12500000000000 : ℝ), (72967454018039/100000000000000 : ℝ), (2631254478311/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2250475973/10000000000 : ℝ)|^93 ≤ (2063441007127/12500000000000 : ℝ)^77
        have hw : |(2250475973/10000000000 : ℝ)|=(2250475973/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(7703300839/10000000000 : ℝ)|^93 ≤ (72967454018039/100000000000000 : ℝ)^77
        have hw : |(7703300839/10000000000 : ℝ)|=(7703300839/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1550395751/10000000000 : ℝ)|^93 ≤ (2631254478311/25000000000000 : ℝ)^77
        have hw : |(1550395751/10000000000 : ℝ)|=(1550395751/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328052_s0_27 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (361776433/400000000 : ℝ)*x 0 + (1484092813/10000000000 : ℝ)*x 1 + (-74673547/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (361776433/400000000 : ℝ)^93 ≤ (44288038681831/50000000000000 : ℝ)^77 := by
    have hnat : (361776433 : ℕ)^93*50000000000000^77 ≤ 44288038681831^77*400000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      361776433 400000000 44288038681831 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1484092813/10000000000 : ℝ)^93 ≤ (199676576697/2000000000000 : ℝ)^77 := by
    have hnat : (1484092813 : ℕ)^93*2000000000000^77 ≤ 199676576697^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1484092813 10000000000 199676576697 2000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (74673547/2500000000 : ℝ)^93 ≤ (720046893609/50000000000000 : ℝ)^77 := by
    have hnat : (74673547 : ℕ)^93*50000000000000^77 ≤ 720046893609^77*2500000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      74673547 2500000000 720046893609 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(361776433/400000000 : ℝ), (1484092813/10000000000 : ℝ), (-74673547/2500000000 : ℝ)] ![(44288038681831/50000000000000 : ℝ), (199676576697/2000000000000 : ℝ), (720046893609/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(361776433/400000000 : ℝ)|^93 ≤ (44288038681831/50000000000000 : ℝ)^77
        have hw : |(361776433/400000000 : ℝ)|=(361776433/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1484092813/10000000000 : ℝ)|^93 ≤ (199676576697/2000000000000 : ℝ)^77
        have hw : |(1484092813/10000000000 : ℝ)|=(1484092813/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-74673547/2500000000 : ℝ)|^93 ≤ (720046893609/50000000000000 : ℝ)^77
        have hw : |(-74673547/2500000000 : ℝ)|=(74673547/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328052_s1_0 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-1893962607/10000000000 : ℝ)*x 0 + (14314469/39062500 : ℝ)*x 1 + (-6265193689/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1893962607/10000000000 : ℝ)^93 ≤ (13403394744741/100000000000000 : ℝ)^77 := by
    have hnat : (1893962607 : ℕ)^93*100000000000000^77 ≤ 13403394744741^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1893962607 10000000000 13403394744741 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (14314469/39062500 : ℝ)^93 ≤ (29745478878177/100000000000000 : ℝ)^77 := by
    have hnat : (14314469 : ℕ)^93*100000000000000^77 ≤ 29745478878177^77*39062500^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      14314469 39062500 29745478878177 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6265193689/10000000000 : ℝ)^93 ≤ (56851126365653/100000000000000 : ℝ)^77 := by
    have hnat : (6265193689 : ℕ)^93*100000000000000^77 ≤ 56851126365653^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6265193689 10000000000 56851126365653 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1893962607/10000000000 : ℝ), (14314469/39062500 : ℝ), (-6265193689/10000000000 : ℝ)] ![(13403394744741/100000000000000 : ℝ), (29745478878177/100000000000000 : ℝ), (56851126365653/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1893962607/10000000000 : ℝ)|^93 ≤ (13403394744741/100000000000000 : ℝ)^77
        have hw : |(-1893962607/10000000000 : ℝ)|=(1893962607/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(14314469/39062500 : ℝ)|^93 ≤ (29745478878177/100000000000000 : ℝ)^77
        have hw : |(14314469/39062500 : ℝ)|=(14314469/39062500 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-6265193689/10000000000 : ℝ)|^93 ≤ (56851126365653/100000000000000 : ℝ)^77
        have hw : |(-6265193689/10000000000 : ℝ)|=(6265193689/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328052_s1_1 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (227278793/500000000 : ℝ)*x 0 + (-695338607/2500000000 : ℝ)*x 1 + (-4692067263/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (227278793/500000000 : ℝ)^93 ≤ (19293390651717/50000000000000 : ℝ)^77 := by
    have hnat : (227278793 : ℕ)^93*50000000000000^77 ≤ 19293390651717^77*500000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      227278793 500000000 19293390651717 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (695338607/2500000000 : ℝ)^93 ≤ (5329876426453/25000000000000 : ℝ)^77 := by
    have hnat : (695338607 : ℕ)^93*25000000000000^77 ≤ 5329876426453^77*2500000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      695338607 2500000000 5329876426453 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4692067263/10000000000 : ℝ)^93 ≤ (10023428242627/25000000000000 : ℝ)^77 := by
    have hnat : (4692067263 : ℕ)^93*25000000000000^77 ≤ 10023428242627^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4692067263 10000000000 10023428242627 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(227278793/500000000 : ℝ), (-695338607/2500000000 : ℝ), (-4692067263/10000000000 : ℝ)] ![(19293390651717/50000000000000 : ℝ), (5329876426453/25000000000000 : ℝ), (10023428242627/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(227278793/500000000 : ℝ)|^93 ≤ (19293390651717/50000000000000 : ℝ)^77
        have hw : |(227278793/500000000 : ℝ)|=(227278793/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-695338607/2500000000 : ℝ)|^93 ≤ (5329876426453/25000000000000 : ℝ)^77
        have hw : |(-695338607/2500000000 : ℝ)|=(695338607/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-4692067263/10000000000 : ℝ)|^93 ≤ (10023428242627/25000000000000 : ℝ)^77
        have hw : |(-4692067263/10000000000 : ℝ)|=(4692067263/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328052_s1_2 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4606329073/10000000000 : ℝ)*x 0 + (5502049091/10000000000 : ℝ)*x 1 + (1751175723/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4606329073/10000000000 : ℝ)^93 ≤ (19605266436567/50000000000000 : ℝ)^77 := by
    have hnat : (4606329073 : ℕ)^93*50000000000000^77 ≤ 19605266436567^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4606329073 10000000000 19605266436567 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5502049091/10000000000 : ℝ)^93 ≤ (48596776843991/100000000000000 : ℝ)^77 := by
    have hnat : (5502049091 : ℕ)^93*100000000000000^77 ≤ 48596776843991^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5502049091 10000000000 48596776843991 100000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1751175723/10000000000 : ℝ)^93 ≤ (487707610639/4000000000000 : ℝ)^77 := by
    have hnat : (1751175723 : ℕ)^93*4000000000000^77 ≤ 487707610639^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1751175723 10000000000 487707610639 4000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4606329073/10000000000 : ℝ), (5502049091/10000000000 : ℝ), (1751175723/10000000000 : ℝ)] ![(19605266436567/50000000000000 : ℝ), (48596776843991/100000000000000 : ℝ), (487707610639/4000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4606329073/10000000000 : ℝ)|^93 ≤ (19605266436567/50000000000000 : ℝ)^77
        have hw : |(4606329073/10000000000 : ℝ)|=(4606329073/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5502049091/10000000000 : ℝ)|^93 ≤ (48596776843991/100000000000000 : ℝ)^77
        have hw : |(5502049091/10000000000 : ℝ)|=(5502049091/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1751175723/10000000000 : ℝ)|^93 ≤ (487707610639/4000000000000 : ℝ)^77
        have hw : |(1751175723/10000000000 : ℝ)|=(1751175723/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c328052_s1_6 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) (x : Fin 3 → ℝ) :
    (672211347/1000000000 : ℝ)*x 0 + (186364581/500000000 : ℝ)*x 1 + (-1202292227/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (672211347/1000000000 : ℝ)^93 ≤ (15474011143907/25000000000000 : ℝ)^77 := by
    have hnat : (672211347 : ℕ)^93*25000000000000^77 ≤ 15474011143907^77*1000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      672211347 1000000000 15474011143907 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (186364581/500000000 : ℝ)^93 ≤ (15181065704293/50000000000000 : ℝ)^77 := by
    have hnat : (186364581 : ℕ)^93*50000000000000^77 ≤ 15181065704293^77*500000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      186364581 500000000 15181065704293 50000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1202292227/10000000000 : ℝ)^93 ≤ (1935456001219/25000000000000 : ℝ)^77 := by
    have hnat : (1202292227 : ℕ)^93*25000000000000^77 ≤ 1935456001219^77*10000000000^93 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1202292227 10000000000 1935456001219 25000000000000 93 77 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (93/16 : ℝ)) 93 77 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(672211347/1000000000 : ℝ), (186364581/500000000 : ℝ), (-1202292227/10000000000 : ℝ)] ![(15474011143907/25000000000000 : ℝ), (15181065704293/50000000000000 : ℝ), (1935456001219/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(672211347/1000000000 : ℝ)|^93 ≤ (15474011143907/25000000000000 : ℝ)^77
        have hw : |(672211347/1000000000 : ℝ)|=(672211347/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(186364581/500000000 : ℝ)|^93 ≤ (15181065704293/50000000000000 : ℝ)^77
        have hw : |(186364581/500000000 : ℝ)|=(186364581/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1202292227/10000000000 : ℝ)|^93 ≤ (1935456001219/25000000000000 : ℝ)^77
        have hw : |(-1202292227/10000000000 : ℝ)|=(1202292227/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c328052 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (8679/4000 : ℝ) (80697/50000 : ℝ) (82433/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, false]]) : False := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (82433/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (82433/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (82433/100000 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (82433/100000 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((-1 : ℝ)*(X 0 2+X 2 2)) ∧ ((-1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((-1 : ℝ)*pair X 1 2) ∧ ((-1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (82433/100000 : ℝ)*P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (82433/100000 : ℝ)*P 2 ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((-1 : ℝ)*(X 0 1+X 1 1)) ∧ ((-1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((-1 : ℝ)*pair X 2 1) ∧ ((-1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base7 : ((1 : ℝ)*T) ≤ (80697/50000 : ℝ) := by
    linarith only [f.Tcap]
  have base12 : ((-1 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    linarith only [(f.coord 0 2).1]
  have base21 : ((1 : ℝ)*X 2 0+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 0).2]
  have base25 : ((1 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 2).2]
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
  have base43 : ((-1 : ℝ)*N 0+(-1 : ℝ)*N 2+(1 : ℝ)*P 1) ≤ (0 : ℝ) := by
    linarith only [f.Ptriangle 1,f.sum]
  have base49 : ((1 : ℝ)*X 0 2+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.1]
  have base53 : ((-1 : ℝ)*N 0+(-1 : ℝ)*N 1+(1 : ℝ)*P 2) ≤ (0 : ℝ) := by
    linarith only [f.Ptriangle 2,f.sum]
  have base59 : ((1 : ℝ)*X 0 1+(1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
    linarith only [order2.1]
  have base60 : ((-1 : ℝ)*X 0 0+(-1 : ℝ)*X 0 1+(-1 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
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
  have s0_pow0 : (1 : ℝ) ^ (91/16 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^91 ≤ (1 : ℝ)^16 := by
      have hnat : (1 : ℕ)^91*1^16 ≤ 1^16*1^91 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 91 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have s0_corner0a : (2 : ℝ) ≤ (11296095383713331/10000000000000000 : ℝ) ^ (91/16 : ℝ) := by
    have hpowers : (2 : ℝ)^16 ≤ (11296095383713331/10000000000000000 : ℝ)^91 := by
      have hnat : (2 : ℕ)^16*10000000000000000^91 ≤ 11296095383713331^91*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 11296095383713331 10000000000000000 16 91 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11296095383713331/10000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have s0_corner0b : (3 : ℝ) ≤ (12130800245449181/10000000000000000 : ℝ) ^ (91/16 : ℝ) := by
    have hpowers : (3 : ℝ)^16 ≤ (12130800245449181/10000000000000000 : ℝ)^91 := by
      have hnat : (3 : ℕ)^16*10000000000000000^91 ≤ 12130800245449181^91*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 12130800245449181 10000000000000000 16 91 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (12130800245449181/10000000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have major_s0_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(1296095383713331/10000000000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(16694097234717/200000000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (91/16 : ℝ)) (rho := (1 : ℝ)) (alpha := (1296095383713331/10000000000000000 : ℝ)) (beta := (16694097234717/200000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow0,s0_corner0a]) (by linarith only [s0_pow0,s0_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, false]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (1 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order0.2.2])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(1296095383713331/10000000000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(16694097234717/200000000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s0_pow1 : (1 : ℝ) ^ (91/16 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^91 ≤ (1 : ℝ)^16 := by
      have hnat : (1 : ℕ)^91*1^16 ≤ 1^16*1^91 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 91 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have s0_corner1a : (2 : ℝ) ≤ (11296095383713331/10000000000000000 : ℝ) ^ (91/16 : ℝ) := by
    have hpowers : (2 : ℝ)^16 ≤ (11296095383713331/10000000000000000 : ℝ)^91 := by
      have hnat : (2 : ℕ)^16*10000000000000000^91 ≤ 11296095383713331^91*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 11296095383713331 10000000000000000 16 91 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11296095383713331/10000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have s0_corner1b : (3 : ℝ) ≤ (12130800245449181/10000000000000000 : ℝ) ^ (91/16 : ℝ) := by
    have hpowers : (3 : ℝ)^16 ≤ (12130800245449181/10000000000000000 : ℝ)^91 := by
      have hnat : (3 : ℕ)^16*10000000000000000^91 ≤ 12130800245449181^91*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 12130800245449181 10000000000000000 16 91 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (12130800245449181/10000000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have major_s0_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(1296095383713331/10000000000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(16694097234717/200000000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (91/16 : ℝ)) (rho := (1 : ℝ)) (alpha := (1296095383713331/10000000000000000 : ℝ)) (beta := (16694097234717/200000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow1,s0_corner1a]) (by linarith only [s0_pow1,s0_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, false]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (1 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order1.2.2])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(1296095383713331/10000000000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(16694097234717/200000000000000 : ℝ)*((-1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s0_pow2 : (1 : ℝ) ^ (91/16 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^91 ≤ (1 : ℝ)^16 := by
      have hnat : (1 : ℕ)^91*1^16 ≤ 1^16*1^91 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 91 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have s0_corner2a : (2 : ℝ) ≤ (11296095383713331/10000000000000000 : ℝ) ^ (91/16 : ℝ) := by
    have hpowers : (2 : ℝ)^16 ≤ (11296095383713331/10000000000000000 : ℝ)^91 := by
      have hnat : (2 : ℕ)^16*10000000000000000^91 ≤ 11296095383713331^91*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 11296095383713331 10000000000000000 16 91 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11296095383713331/10000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have s0_corner2b : (3 : ℝ) ≤ (12130800245449181/10000000000000000 : ℝ) ^ (91/16 : ℝ) := by
    have hpowers : (3 : ℝ)^16 ≤ (12130800245449181/10000000000000000 : ℝ)^91 := by
      have hnat : (3 : ℕ)^16*10000000000000000^91 ≤ 12130800245449181^91*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 12130800245449181 10000000000000000 16 91 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (12130800245449181/10000000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have major_s0_2 : P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2))+(1296095383713331/10000000000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(16694097234717/200000000000000 : ℝ)*((-1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (91/16 : ℝ)) (rho := (1 : ℝ)) (alpha := (1296095383713331/10000000000000000 : ℝ)) (beta := (16694097234717/200000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow2,s0_corner2a]) (by linarith only [s0_pow2,s0_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, false]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (1 : ℝ)*((-1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order2.2.2])
    change lpNorm p (pair X 2) ≤ ((-1 : ℝ)*pair X 2 2)+(1296095383713331/10000000000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(16694097234717/200000000000000 : ℝ)*((-1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s0_0 : ((-587140757/10000000000 : ℝ)*X 0 0+(669303391/2000000000 : ℝ)*X 0 1+(-7450537403/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c328052_s0_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_1 : ((1233012587/2500000000 : ℝ)*X 1 0+(-543168533/2500000000 : ℝ)*X 1 1+(-967429127/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c328052_s0_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_2 : ((4932050327/10000000000 : ℝ)*X 2 0+(96301553/156250000 : ℝ)*X 2 1+(339377863/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c328052_s0_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_7 : ((-1255745871/10000000000 : ℝ)*X 0 0+(1216039357/10000000000 : ℝ)*X 0 1+(-1731015393/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c328052_s0_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_8 : ((1546470503/5000000000 : ℝ)*X 1 0+(-592608307/5000000000 : ℝ)*X 1 1+(-7280111439/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c328052_s0_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_9 : ((3092934107/10000000000 : ℝ)*X 2 0+(3944420067/5000000000 : ℝ)*X 2 1+(158107831/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c328052_s0_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_13 : ((401348347/1000000000 : ℝ)*X 0 0+(3548889033/5000000000 : ℝ)*X 0 1+(-41208391/2500000000 : ℝ)*X 0 2+(401348347/1000000000 : ℝ)*X 1 0+(3548889033/5000000000 : ℝ)*X 1 1+(-41208391/2500000000 : ℝ)*X 1 2+(401348347/1000000000 : ℝ)*X 2 0+(3548889033/5000000000 : ℝ)*X 2 1+(-41208391/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c328052_s0_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_14 : ((-37234403/2000000000 : ℝ)*X 0 0+(70264661/400000000 : ℝ)*X 0 1+(-8906545201/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c328052_s0_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_15 : ((341305749/2000000000 : ℝ)*X 1 0+(-1186372681/5000000000 : ℝ)*X 1 1+(-1873614769/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c328052_s0_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_16 : ((7176102387/10000000000 : ℝ)*X 2 0+(3874181977/10000000000 : ℝ)*X 2 1+(258085379/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c328052_s0_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_20 : ((515813611/625000000 : ℝ)*X 0 0+(643502207/2500000000 : ℝ)*X 0 1+(-16961923/625000000 : ℝ)*X 0 2+(515813611/625000000 : ℝ)*X 1 0+(643502207/2500000000 : ℝ)*X 1 1+(-16961923/625000000 : ℝ)*X 1 2+(515813611/625000000 : ℝ)*X 2 0+(643502207/2500000000 : ℝ)*X 2 1+(-16961923/625000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c328052_s0_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_21 : ((-3335091/5000000000 : ℝ)*X 0 0+(934739899/2000000000 : ℝ)*X 0 1+(-3279253293/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c328052_s0_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_22 : ((52763/78125 : ℝ)*X 1 0+(-2086634547/10000000000 : ℝ)*X 1 1+(-2928131437/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c328052_s0_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_23 : ((2250475973/10000000000 : ℝ)*X 2 0+(7703300839/10000000000 : ℝ)*X 2 1+(1550395751/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c328052_s0_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_27 : ((361776433/400000000 : ℝ)*X 0 0+(1484092813/10000000000 : ℝ)*X 0 1+(-74673547/2500000000 : ℝ)*X 0 2+(361776433/400000000 : ℝ)*X 1 0+(1484092813/10000000000 : ℝ)*X 1 1+(-74673547/2500000000 : ℝ)*X 1 2+(361776433/400000000 : ℝ)*X 2 0+(1484092813/10000000000 : ℝ)*X 2 1+(-74673547/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c328052_s0_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s0_0 : (0 : ℝ) ≤ ((58233/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(58233/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (162500546907738993/10000000000000000000000 : ℝ) := by norm_num
    linear_combination (198609518397/200000000000 : ℝ)*(base7) + (863708779/200000000000 : ℝ)*(base39) + (60272504757/1000000000000 : ℝ)*(base59) + (1740623382483/1000000000000 : ℝ)*(major_s0_0) + (1740623382483/1000000000000 : ℝ)*(major_s0_1) + (1740623382483/1000000000000 : ℝ)*(major_s0_2) + (9131487/1000000000000 : ℝ)*(sp_s0_0) + (807321/200000000000 : ℝ)*(sp_s0_1) + (268092709217/125000000000 : ℝ)*(sp_s0_7) + (2144758527723/1000000000000 : ℝ)*(sp_s0_8) + (134048661983/62500000000 : ℝ)*(sp_s0_9) + (1795270604997/1000000000000 : ℝ)*(sp_s0_13) + (5557301/200000000000 : ℝ)*(sp_s0_14) + (16027401/1000000000000 : ℝ)*(sp_s0_15) + (200555753253/250000000000 : ℝ)*(f.failure) + (134048661983/62500000000 : ℝ)*(f.sum) + (233802888980873/5000000000000000000000000000 : ℝ)*base63 + (57414932542311/200000000000000000000000000 : ℝ)*base64 + (52591309017689/200000000000000000000000000 : ℝ)*base67 + (4922545174019127/10000000000000000000000000000 : ℝ)*base68 + (1914788317865323/10000000000000000000000000000 : ℝ)*base71 + (238156384382311/200000000000000000000000000 : ℝ)*base73 + (1618172447019127/10000000000000000000000000000 : ℝ)*base74 + (403413315019127/10000000000000000000000000000 : ℝ)*base76 + (137154867/500000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base83 + (213/1000000000000000 : ℝ)*base86 + (213/1000000000000000 : ℝ)*base88 + (213/1000000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s0_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(14777/25000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(14777/25000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (825355065730021156407/62500000000000000000000000 : ℝ) := by norm_num
    linear_combination (1025905467171/1000000000000 : ℝ)*(base7) + (565529/1000000000000 : ℝ)*(base39) + (115249/500000000000 : ℝ)*(base49) + (1913403/1000000000000 : ℝ)*(base53) + (57630446899/1000000000000 : ℝ)*(base59) + (1546487813261/1000000000000 : ℝ)*(major_s0_0) + (1546487813261/1000000000000 : ℝ)*(major_s0_1) + (773242949929/500000000000 : ℝ)*(major_s0_2) + (36945717/1000000000000 : ℝ)*(sp_s0_8) + (914151689483/500000000000 : ℝ)*(sp_s0_14) + (1828266433249/1000000000000 : ℝ)*(sp_s0_15) + (1828305292369/1000000000000 : ℝ)*(sp_s0_16) + (1738630639861/1000000000000 : ℝ)*(sp_s0_20) + (1508521/62500000000 : ℝ)*(sp_s0_27) + (712749309027/1000000000000 : ℝ)*(f.failure) + (1828305292369/1000000000000 : ℝ)*(f.sum) + (3943891483889389/10000000000000000000000000000 : ℝ)*base63 + (12810816254907/100000000000000000000000000 : ℝ)*base65 + (20052829457863/200000000000000000000000000 : ℝ)*base67 + (1440734451303499/5000000000000000000000000000 : ℝ)*base69 + (2251950435773091/10000000000000000000000000000 : ℝ)*base71 + (75220244242137/200000000000000000000000000 : ℝ)*base73 + (2910781145282391/10000000000000000000000000000 : ℝ)*base75 + (518092695282391/10000000000000000000000000000 : ℝ)*base77 + (946369113/2000000000000000000000 : ℝ)*base79 + (1333/4000000000000000 : ℝ)*base87 + (1333/4000000000000000 : ℝ)*base89 + (1333/4000000000000000 : ℝ)*base91 + (1/1000000000000 : ℝ)*base92 + hcertificate_margin
  have ratio_s0_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-2377/5000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-2377/5000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (27003900307710616888611/2500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (806703754223/1000000000000 : ℝ)*(base7) + (407343344157/1000000000000 : ℝ)*(base39) + (23449/500000000000 : ℝ)*(base43) + (27725510613/250000000000 : ℝ)*(base49) + (305254566009/1000000000000 : ℝ)*(base59) + (862395716423/500000000000 : ℝ)*(major_s0_0) + (1724791385947/1000000000000 : ℝ)*(major_s0_1) + (862395716423/500000000000 : ℝ)*(major_s0_2) + (200911/125000000000 : ℝ)*(sp_s0_2) + (66745589/1000000000000 : ℝ)*(sp_s0_9) + (555165597379/250000000000 : ℝ)*(sp_s0_21) + (1110331218207/500000000000 : ℝ)*(sp_s0_22) + (1110297018319/500000000000 : ℝ)*(sp_s0_23) + (1601630097279/1000000000000 : ℝ)*(sp_s0_27) + (49682896441/62500000000 : ℝ)*(f.failure) + (1110331218207/500000000000 : ℝ)*(f.sum) + (2936738831570517/10000000000000000000000000000 : ℝ)*base62 + (4237094872709/100000000000000000000000000 : ℝ)*base65 + (75609257761999/200000000000000000000000000 : ℝ)*base66 + (1245403213235013/5000000000000000000000000000 : ℝ)*base69 + (1745872983370463/5000000000000000000000000000 : ℝ)*base71 + (11420983642709/100000000000000000000000000 : ℝ)*base72 + (3517715681959457/10000000000000000000000000000 : ℝ)*base75 + (1710807335235013/5000000000000000000000000000 : ℝ)*base77 + (43388537212583/200000000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base84 + (61/250000000000000 : ℝ)*base86 + (189/250000000000000 : ℝ)*base89 + (61/250000000000000 : ℝ)*base90 + hcertificate_margin
  have s1_pow0 : (58233/100000 : ℝ) ^ (91/16 : ℝ) ≤ (4617422576119270303/100000000000000000000 : ℝ) := by
    have hpowers : (58233/100000 : ℝ)^91 ≤ (4617422576119270303/100000000000000000000 : ℝ)^16 := by
      have hnat : (58233 : ℕ)^91*100000000000000000000^16 ≤ 4617422576119270303^16*100000^91 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        58233 100000 4617422576119270303 100000000000000000000 91 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (58233/100000 : ℝ)) (X := (4617422576119270303/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have s1_corner0a : (104617422576119270303/100000000000000000000 : ℝ) ≤ (5039841337287613/5000000000000000 : ℝ) ^ (91/16 : ℝ) := by
    have hpowers : (104617422576119270303/100000000000000000000 : ℝ)^16 ≤ (5039841337287613/5000000000000000 : ℝ)^91 := by
      have hnat : (104617422576119270303 : ℕ)^16*5000000000000000^91 ≤ 5039841337287613^91*100000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        104617422576119270303 100000000000000000000 5039841337287613 5000000000000000 16 91 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5039841337287613/5000000000000000 : ℝ)) (X := (104617422576119270303/100000000000000000000 : ℝ)) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have s1_corner0b : (54617422576119270303/50000000000000000000 : ℝ) ≤ (10156517611204587/10000000000000000 : ℝ) ^ (91/16 : ℝ) := by
    have hpowers : (54617422576119270303/50000000000000000000 : ℝ)^16 ≤ (10156517611204587/10000000000000000 : ℝ)^91 := by
      have hnat : (54617422576119270303 : ℕ)^16*10000000000000000^91 ≤ 10156517611204587^91*50000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        54617422576119270303 50000000000000000000 10156517611204587 10000000000000000 16 91 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10156517611204587/10000000000000000 : ℝ)) (X := (54617422576119270303/50000000000000000000 : ℝ)) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have major_s1_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(39841337287613/2911650000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(76834936629361/5823300000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (91/16 : ℝ)) (rho := (58233/100000 : ℝ)) (alpha := (39841337287613/2911650000000000 : ℝ)) (beta := (76834936629361/5823300000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow0,s1_corner0a]) (by linarith only [s1_pow0,s1_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, false]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (58233/100000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(39841337287613/2911650000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(76834936629361/5823300000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow1 : (14777/25000 : ℝ) ^ (91/16 : ℝ) ≤ (5026181070476965653/100000000000000000000 : ℝ) := by
    have hpowers : (14777/25000 : ℝ)^91 ≤ (5026181070476965653/100000000000000000000 : ℝ)^16 := by
      have hnat : (14777 : ℕ)^91*100000000000000000000^16 ≤ 5026181070476965653^16*25000^91 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        14777 25000 5026181070476965653 100000000000000000000 91 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (14777/25000 : ℝ)) (X := (5026181070476965653/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have s1_corner1a : (105026181070476965653/100000000000000000000 : ℝ) ≤ (10086596048758013/10000000000000000 : ℝ) ^ (91/16 : ℝ) := by
    have hpowers : (105026181070476965653/100000000000000000000 : ℝ)^16 ≤ (10086596048758013/10000000000000000 : ℝ)^91 := by
      have hnat : (105026181070476965653 : ℕ)^16*10000000000000000^91 ≤ 10086596048758013^91*100000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        105026181070476965653 100000000000000000000 10086596048758013 10000000000000000 16 91 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10086596048758013/10000000000000000 : ℝ)) (X := (105026181070476965653/100000000000000000000 : ℝ)) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have s1_corner1b : (55026181070476965653/50000000000000000000 : ℝ) ≤ (63561507959903/62500000000000 : ℝ) ^ (91/16 : ℝ) := by
    have hpowers : (55026181070476965653/50000000000000000000 : ℝ)^16 ≤ (63561507959903/62500000000000 : ℝ)^91 := by
      have hnat : (55026181070476965653 : ℕ)^16*62500000000000^91 ≤ 63561507959903^91*50000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        55026181070476965653 50000000000000000000 63561507959903 62500000000000 16 91 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (63561507959903/62500000000000 : ℝ)) (X := (55026181070476965653/50000000000000000000 : ℝ)) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have major_s1_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(86596048758013/5910800000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(83245224826467/5910800000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (91/16 : ℝ)) (rho := (14777/25000 : ℝ)) (alpha := (86596048758013/5910800000000000 : ℝ)) (beta := (83245224826467/5910800000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow1,s1_corner1a]) (by linarith only [s1_pow1,s1_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, false]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (14777/25000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(86596048758013/5910800000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(83245224826467/5910800000000000 : ℝ)*((-1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow2 : (2377/5000 : ℝ) ^ (91/16 : ℝ) ≤ (1456377871044253617/100000000000000000000 : ℝ) := by
    have hpowers : (2377/5000 : ℝ)^91 ≤ (1456377871044253617/100000000000000000000 : ℝ)^16 := by
      have hnat : (2377 : ℕ)^91*100000000000000000000^16 ≤ 1456377871044253617^16*5000^91 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2377 5000 1456377871044253617 100000000000000000000 91 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2377/5000 : ℝ)) (X := (1456377871044253617/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have s1_corner2a : (101456377871044253617/100000000000000000000 : ℝ) ≤ (5012727155620313/5000000000000000 : ℝ) ^ (91/16 : ℝ) := by
    have hpowers : (101456377871044253617/100000000000000000000 : ℝ)^16 ≤ (5012727155620313/5000000000000000 : ℝ)^91 := by
      have hnat : (101456377871044253617 : ℕ)^16*5000000000000000^91 ≤ 5012727155620313^91*100000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        101456377871044253617 100000000000000000000 5012727155620313 5000000000000000 16 91 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5012727155620313/5000000000000000 : ℝ)) (X := (101456377871044253617/100000000000000000000 : ℝ)) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have s1_corner2b : (51456377871044253617/50000000000000000000 : ℝ) ≤ (2010121847448681/2000000000000000 : ℝ) ^ (91/16 : ℝ) := by
    have hpowers : (51456377871044253617/50000000000000000000 : ℝ)^16 ≤ (2010121847448681/2000000000000000 : ℝ)^91 := by
      have hnat : (51456377871044253617 : ℕ)^16*2000000000000000^91 ≤ 2010121847448681^91*50000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        51456377871044253617 50000000000000000000 2010121847448681 2000000000000000 16 91 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2010121847448681/2000000000000000 : ℝ)) (X := (51456377871044253617/50000000000000000000 : ℝ)) (by norm_num) 91 16 (by norm_num) hpowers
    exact h
  have major_s1_2 : P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2))+(12727155620313/2377000000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(25154926002779/4754000000000000 : ℝ)*((-1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (91/16 : ℝ)) (rho := (2377/5000 : ℝ)) (alpha := (12727155620313/2377000000000000 : ℝ)) (beta := (25154926002779/4754000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow2,s1_corner2a]) (by linarith only [s1_pow2,s1_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, false]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (2377/5000 : ℝ)*((-1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_2])
    change lpNorm p (pair X 2) ≤ ((-1 : ℝ)*pair X 2 2)+(12727155620313/2377000000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(25154926002779/4754000000000000 : ℝ)*((-1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s1_0 : ((-1893962607/10000000000 : ℝ)*X 0 0+(14314469/39062500 : ℝ)*X 0 1+(-6265193689/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c328052_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_1 : ((227278793/500000000 : ℝ)*X 1 0+(-695338607/2500000000 : ℝ)*X 1 1+(-4692067263/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c328052_s1_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_2 : ((4606329073/10000000000 : ℝ)*X 2 0+(5502049091/10000000000 : ℝ)*X 2 1+(1751175723/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c328052_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_6 : ((672211347/1000000000 : ℝ)*X 0 0+(186364581/500000000 : ℝ)*X 0 1+(-1202292227/10000000000 : ℝ)*X 0 2+(672211347/1000000000 : ℝ)*X 1 0+(186364581/500000000 : ℝ)*X 1 1+(-1202292227/10000000000 : ℝ)*X 1 2+(672211347/1000000000 : ℝ)*X 2 0+(186364581/500000000 : ℝ)*X 2 1+(-1202292227/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c328052_s1_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have hsep : (-20037/2000 : ℝ) < ((-8679/4000 : ℝ)*P 0+(-8679/4000 : ℝ)*P 1+(-8679/4000 : ℝ)*P 2+(1 : ℝ)*T) := by
    have hcertificate_margin : (-20037/2000 : ℝ) < (-970134290805077334327688606233046401/97401428117000000000000000000000000 : ℝ) := by norm_num
    linear_combination (74647/1000000000000 : ℝ)*(base12) + (7689/200000000000 : ℝ)*(base21) + (99/1600000000 : ℝ)*(base25) + (231550081497/500000000000 : ℝ)*(base39) + (42937/500000000000 : ℝ)*(base49) + (568904571681/1000000000000 : ℝ)*(base59) + (77/4000000000 : ℝ)*(base60) + (8679/4000 : ℝ)*(major_s1_0) + (8679/4000 : ℝ)*(major_s1_1) + (2169750031359/1000000000000 : ℝ)*(major_s1_2) + (207503427957/62500000000 : ℝ)*(sp_s1_0) + (3320054921959/1000000000000 : ℝ)*(sp_s1_1) + (3320054790279/1000000000000 : ℝ)*(sp_s1_2) + (1 : ℝ)*(sp_s1_6) + (16600274453/5000000000 : ℝ)*(f.sum) + (11951655343846588241/35124929000000000000000000000000 : ℝ)*base62 + (2526800246333861/4754000000000000000000000000 : ℝ)*base64 + (381744734981/577226562500000000000000 : ℝ)*base67 + (507096577802633/2377000000000000000000000000 : ℝ)*base68 + (62497008870967027871/92279894000000000000000000000000 : ℝ)*base70 + (108296933420187/194110000000000000000000000 : ℝ)*base73 + (68247280589841/147770000000000000000000000 : ℝ)*base75 + (42556830603121/194110000000000000000000000 : ℝ)*base77 + (283010917859796743/409766210000000000000000000000 : ℝ)*base79 + (31359/1000000000000 : ℝ)*base81 + (31359/1000000000000 : ℝ)*base83 + (1/1000000000000 : ℝ)*base84 + (31359/1000000000000 : ℝ)*base90 + hcertificate_margin
  linarith only [hsep,f.failure]

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem coarse_distinct_p028_b025 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ))
    (c : Fin 88) (hlo : 52 ≤ c.val) (hhi : c.val < 56)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (8679/4000 : ℝ) (80697/50000 : ℝ) (82433/100000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by
  have hc : c=52 ∨ c=53 ∨ c=54 ∨ c=55 := by omega
  rcases hc with rfl|rfl|rfl|rfl
  · exact collision_c328052 p hpa (by linarith only [hpb]) X hX
  · exact collision_c328053 p hpa (by linarith only [hpb]) X hX
  · exact collision_c328054 p hpa (by linarith only [hpb]) X hX
  · exact collision_c328055 p hpa (by linarith only [hpb]) X hX

end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ))
    (c : Fin 88) (hlo : 52 ≤ c.val) (hhi : c.val < 56)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (8679/4000 : ℝ) (80697/50000 : ℝ) (82433/100000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p028_b025 p hpa hpb c hlo hhi hn63 hn87 X hX

#print axioms solution

-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c310049_s1
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T22:25:28.149658+00:00
-- url     : https://prove2.me/submissions/5e403145-e480-4c70-a47d-8177457dc0bb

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
theorem collision_support_c310049_s1_s1_0 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (-3664792243/10000000000 : ℝ)*x 0 + (1832445709/5000000000 : ℝ)*x 1 + (2685886663/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3664792243/10000000000 : ℝ)^9 ≤ (1375504571207/5000000000000 : ℝ)^7 := by
    have hnat : (3664792243 : ℕ)^9*5000000000000^7 ≤ 1375504571207^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3664792243 10000000000 1375504571207 5000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1832445709/5000000000 : ℝ)^9 ≤ (5502209719689/20000000000000 : ℝ)^7 := by
    have hnat : (1832445709 : ℕ)^9*20000000000000^7 ≤ 5502209719689^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1832445709 5000000000 5502209719689 20000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2685886663/5000000000 : ℝ)^9 ≤ (11244714991163/25000000000000 : ℝ)^7 := by
    have hnat : (2685886663 : ℕ)^9*25000000000000^7 ≤ 11244714991163^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2685886663 5000000000 11244714991163 25000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-3664792243/10000000000 : ℝ), (1832445709/5000000000 : ℝ), (2685886663/5000000000 : ℝ)] ![(1375504571207/5000000000000 : ℝ), (5502209719689/20000000000000 : ℝ), (11244714991163/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-3664792243/10000000000 : ℝ)|^9 ≤ (1375504571207/5000000000000 : ℝ)^7
        have hw : |(-3664792243/10000000000 : ℝ)|=(3664792243/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1832445709/5000000000 : ℝ)|^9 ≤ (5502209719689/20000000000000 : ℝ)^7
        have hw : |(1832445709/5000000000 : ℝ)|=(1832445709/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2685886663/5000000000 : ℝ)|^9 ≤ (11244714991163/25000000000000 : ℝ)^7
        have hw : |(2685886663/5000000000 : ℝ)|=(2685886663/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310049_s1_s1_1 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (2774037499/10000000000 : ℝ)*x 0 + (-2774112569/10000000000 : ℝ)*x 1 + (1713708253/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2774037499/10000000000 : ℝ)^9 ≤ (19230986541331/100000000000000 : ℝ)^7 := by
    have hnat : (2774037499 : ℕ)^9*100000000000000^7 ≤ 19230986541331^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2774037499 10000000000 19230986541331 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2774112569/10000000000 : ℝ)^9 ≤ (769266226317/4000000000000 : ℝ)^7 := by
    have hnat : (2774112569 : ℕ)^9*4000000000000^7 ≤ 769266226317^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2774112569 10000000000 769266226317 4000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1713708253/2500000000 : ℝ)^9 ≤ (30768678896031/50000000000000 : ℝ)^7 := by
    have hnat : (1713708253 : ℕ)^9*50000000000000^7 ≤ 30768678896031^7*2500000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1713708253 2500000000 30768678896031 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2774037499/10000000000 : ℝ), (-2774112569/10000000000 : ℝ), (1713708253/2500000000 : ℝ)] ![(19230986541331/100000000000000 : ℝ), (769266226317/4000000000000 : ℝ), (30768678896031/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2774037499/10000000000 : ℝ)|^9 ≤ (19230986541331/100000000000000 : ℝ)^7
        have hw : |(2774037499/10000000000 : ℝ)|=(2774037499/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2774112569/10000000000 : ℝ)|^9 ≤ (769266226317/4000000000000 : ℝ)^7
        have hw : |(-2774112569/10000000000 : ℝ)|=(2774112569/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1713708253/2500000000 : ℝ)|^9 ≤ (30768678896031/50000000000000 : ℝ)^7
        have hw : |(1713708253/2500000000 : ℝ)|=(1713708253/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310049_s1_s1_2 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (2764908823/5000000000 : ℝ)*x 0 + (2764847449/5000000000 : ℝ)*x 1 + (-75701337/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2764908823/5000000000 : ℝ)^9 ≤ (23343695912501/50000000000000 : ℝ)^7 := by
    have hnat : (2764908823 : ℕ)^9*50000000000000^7 ≤ 23343695912501^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2764908823 5000000000 23343695912501 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2764847449/5000000000 : ℝ)^9 ≤ (46686059389119/100000000000000 : ℝ)^7 := by
    have hnat : (2764847449 : ℕ)^9*100000000000000^7 ≤ 46686059389119^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2764847449 5000000000 46686059389119 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (75701337/625000000 : ℝ)^9 ≤ (1656637193731/25000000000000 : ℝ)^7 := by
    have hnat : (75701337 : ℕ)^9*25000000000000^7 ≤ 1656637193731^7*625000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      75701337 625000000 1656637193731 25000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2764908823/5000000000 : ℝ), (2764847449/5000000000 : ℝ), (-75701337/625000000 : ℝ)] ![(23343695912501/50000000000000 : ℝ), (46686059389119/100000000000000 : ℝ), (1656637193731/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2764908823/5000000000 : ℝ)|^9 ≤ (23343695912501/50000000000000 : ℝ)^7
        have hw : |(2764908823/5000000000 : ℝ)|=(2764908823/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2764847449/5000000000 : ℝ)|^9 ≤ (46686059389119/100000000000000 : ℝ)^7
        have hw : |(2764847449/5000000000 : ℝ)|=(2764847449/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-75701337/625000000 : ℝ)|^9 ≤ (1656637193731/25000000000000 : ℝ)^7
        have hw : |(-75701337/625000000 : ℝ)|=(75701337/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310049_s1_s1_6 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (2635777787/5000000000 : ℝ)*x 0 + (2635719279/5000000000 : ℝ)*x 1 + (60829993/312500000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2635777787/5000000000 : ℝ)^9 ≤ (5487856443021/12500000000000 : ℝ)^7 := by
    have hnat : (2635777787 : ℕ)^9*12500000000000^7 ≤ 5487856443021^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2635777787 5000000000 5487856443021 12500000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2635719279/5000000000 : ℝ)^9 ≤ (43901598569529/100000000000000 : ℝ)^7 := by
    have hnat : (2635719279 : ℕ)^9*100000000000000^7 ≤ 43901598569529^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2635719279 5000000000 43901598569529 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (60829993/312500000 : ℝ)^9 ≤ (12195549862253/100000000000000 : ℝ)^7 := by
    have hnat : (60829993 : ℕ)^9*100000000000000^7 ≤ 12195549862253^7*312500000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      60829993 312500000 12195549862253 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2635777787/5000000000 : ℝ), (2635719279/5000000000 : ℝ), (60829993/312500000 : ℝ)] ![(5487856443021/12500000000000 : ℝ), (43901598569529/100000000000000 : ℝ), (12195549862253/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2635777787/5000000000 : ℝ)|^9 ≤ (5487856443021/12500000000000 : ℝ)^7
        have hw : |(2635777787/5000000000 : ℝ)|=(2635777787/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2635719279/5000000000 : ℝ)|^9 ≤ (43901598569529/100000000000000 : ℝ)^7
        have hw : |(2635719279/5000000000 : ℝ)|=(2635719279/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(60829993/312500000 : ℝ)|^9 ≤ (12195549862253/100000000000000 : ℝ)^7
        have hw : |(60829993/312500000 : ℝ)|=(60829993/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310049_s1_s1_7 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (-3309130893/10000000000 : ℝ)*x 0 + (1447161493/5000000000 : ℝ)*x 1 + (6331499603/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3309130893/10000000000 : ℝ)^9 ≤ (6031556048711/25000000000000 : ℝ)^7 := by
    have hnat : (3309130893 : ℕ)^9*25000000000000^7 ≤ 6031556048711^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3309130893 10000000000 6031556048711 25000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1447161493/5000000000 : ℝ)^9 ≤ (20309689207661/100000000000000 : ℝ)^7 := by
    have hnat : (1447161493 : ℕ)^9*100000000000000^7 ≤ 20309689207661^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1447161493 5000000000 20309689207661 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6331499603/10000000000 : ℝ)^9 ≤ (6945510823161/12500000000000 : ℝ)^7 := by
    have hnat : (6331499603 : ℕ)^9*12500000000000^7 ≤ 6945510823161^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6331499603 10000000000 6945510823161 12500000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-3309130893/10000000000 : ℝ), (1447161493/5000000000 : ℝ), (6331499603/10000000000 : ℝ)] ![(6031556048711/25000000000000 : ℝ), (20309689207661/100000000000000 : ℝ), (6945510823161/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-3309130893/10000000000 : ℝ)|^9 ≤ (6031556048711/25000000000000 : ℝ)^7
        have hw : |(-3309130893/10000000000 : ℝ)|=(3309130893/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1447161493/5000000000 : ℝ)|^9 ≤ (20309689207661/100000000000000 : ℝ)^7
        have hw : |(1447161493/5000000000 : ℝ)|=(1447161493/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(6331499603/10000000000 : ℝ)|^9 ≤ (6945510823161/12500000000000 : ℝ)^7
        have hw : |(6331499603/10000000000 : ℝ)|=(6331499603/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310049_s1_s1_8 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (1221454973/5000000000 : ℝ)*x 0 + (-106834251/500000000 : ℝ)*x 1 + (473170363/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1221454973/5000000000 : ℝ)^9 ≤ (8165708615069/50000000000000 : ℝ)^7 := by
    have hnat : (1221454973 : ℕ)^9*50000000000000^7 ≤ 8165708615069^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1221454973 5000000000 8165708615069 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (106834251/500000000 : ℝ)^9 ≤ (2749589040681/20000000000000 : ℝ)^7 := by
    have hnat : (106834251 : ℕ)^9*20000000000000^7 ≤ 2749589040681^7*500000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      106834251 500000000 2749589040681 20000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (473170363/625000000 : ℝ)^9 ≤ (69920637542837/100000000000000 : ℝ)^7 := by
    have hnat : (473170363 : ℕ)^9*100000000000000^7 ≤ 69920637542837^7*625000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      473170363 625000000 69920637542837 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1221454973/5000000000 : ℝ), (-106834251/500000000 : ℝ), (473170363/625000000 : ℝ)] ![(8165708615069/50000000000000 : ℝ), (2749589040681/20000000000000 : ℝ), (69920637542837/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1221454973/5000000000 : ℝ)|^9 ≤ (8165708615069/50000000000000 : ℝ)^7
        have hw : |(1221454973/5000000000 : ℝ)|=(1221454973/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-106834251/500000000 : ℝ)|^9 ≤ (2749589040681/20000000000000 : ℝ)^7
        have hw : |(-106834251/500000000 : ℝ)|=(106834251/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(473170363/625000000 : ℝ)|^9 ≤ (69920637542837/100000000000000 : ℝ)^7
        have hw : |(473170363/625000000 : ℝ)|=(473170363/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310049_s1_s1_9 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (498056677/1000000000 : ℝ)*x 0 + (6540534701/10000000000 : ℝ)*x 1 + (-82973477/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (498056677/1000000000 : ℝ)^9 ≤ (4081191615159/10000000000000 : ℝ)^7 := by
    have hnat : (498056677 : ℕ)^9*10000000000000^7 ≤ 4081191615159^7*1000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      498056677 1000000000 4081191615159 10000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6540534701/10000000000 : ℝ)^9 ≤ (57933708097299/100000000000000 : ℝ)^7 := by
    have hnat : (6540534701 : ℕ)^9*100000000000000^7 ≤ 57933708097299^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6540534701 10000000000 57933708097299 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (82973477/2500000000 : ℝ)^9 ≤ (627187871191/50000000000000 : ℝ)^7 := by
    have hnat : (82973477 : ℕ)^9*50000000000000^7 ≤ 627187871191^7*2500000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      82973477 2500000000 627187871191 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(498056677/1000000000 : ℝ), (6540534701/10000000000 : ℝ), (-82973477/2500000000 : ℝ)] ![(4081191615159/10000000000000 : ℝ), (57933708097299/100000000000000 : ℝ), (627187871191/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(498056677/1000000000 : ℝ)|^9 ≤ (4081191615159/10000000000000 : ℝ)^7
        have hw : |(498056677/1000000000 : ℝ)|=(498056677/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(6540534701/10000000000 : ℝ)|^9 ≤ (57933708097299/100000000000000 : ℝ)^7
        have hw : |(6540534701/10000000000 : ℝ)|=(6540534701/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-82973477/2500000000 : ℝ)|^9 ≤ (627187871191/50000000000000 : ℝ)^7
        have hw : |(-82973477/2500000000 : ℝ)|=(82973477/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310049_s1_s1_12 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (49392229/100000000 : ℝ)*x 0 + (3243120739/5000000000 : ℝ)*x 1 + (66638709/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (49392229/100000000 : ℝ)^9 ≤ (2018842891853/5000000000000 : ℝ)^7 := by
    have hnat : (49392229 : ℕ)^9*5000000000000^7 ≤ 2018842891853^7*100000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      49392229 100000000 2018842891853 5000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3243120739/5000000000 : ℝ)^9 ≤ (11463226017521/20000000000000 : ℝ)^7 := by
    have hnat : (3243120739 : ℕ)^9*20000000000000^7 ≤ 11463226017521^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3243120739 5000000000 11463226017521 20000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (66638709/1250000000 : ℝ)^9 ≤ (576753015521/25000000000000 : ℝ)^7 := by
    have hnat : (66638709 : ℕ)^9*25000000000000^7 ≤ 576753015521^7*1250000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      66638709 1250000000 576753015521 25000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(49392229/100000000 : ℝ), (3243120739/5000000000 : ℝ), (66638709/1250000000 : ℝ)] ![(2018842891853/5000000000000 : ℝ), (11463226017521/20000000000000 : ℝ), (576753015521/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(49392229/100000000 : ℝ)|^9 ≤ (2018842891853/5000000000000 : ℝ)^7
        have hw : |(49392229/100000000 : ℝ)|=(49392229/100000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3243120739/5000000000 : ℝ)|^9 ≤ (11463226017521/20000000000000 : ℝ)^7
        have hw : |(3243120739/5000000000 : ℝ)|=(3243120739/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(66638709/1250000000 : ℝ)|^9 ≤ (576753015521/25000000000000 : ℝ)^7
        have hw : |(66638709/1250000000 : ℝ)|=(66638709/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310049_s1_s1_13 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (-723556133/2500000000 : ℝ)*x 0 + (103413339/312500000 : ℝ)*x 1 + (395718663/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (723556133/2500000000 : ℝ)^9 ≤ (10154400482111/50000000000000 : ℝ)^7 := by
    have hnat : (723556133 : ℕ)^9*50000000000000^7 ≤ 10154400482111^7*2500000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      723556133 2500000000 10154400482111 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (103413339/312500000 : ℝ)^9 ≤ (12063561835123/50000000000000 : ℝ)^7 := by
    have hnat : (103413339 : ℕ)^9*50000000000000^7 ≤ 12063561835123^7*312500000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      103413339 312500000 12063561835123 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (395718663/625000000 : ℝ)^9 ≤ (5556407535851/10000000000000 : ℝ)^7 := by
    have hnat : (395718663 : ℕ)^9*10000000000000^7 ≤ 5556407535851^7*625000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      395718663 625000000 5556407535851 10000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-723556133/2500000000 : ℝ), (103413339/312500000 : ℝ), (395718663/625000000 : ℝ)] ![(10154400482111/50000000000000 : ℝ), (12063561835123/50000000000000 : ℝ), (5556407535851/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-723556133/2500000000 : ℝ)|^9 ≤ (10154400482111/50000000000000 : ℝ)^7
        have hw : |(-723556133/2500000000 : ℝ)|=(723556133/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(103413339/312500000 : ℝ)|^9 ≤ (12063561835123/50000000000000 : ℝ)^7
        have hw : |(103413339/312500000 : ℝ)|=(103413339/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(395718663/625000000 : ℝ)|^9 ≤ (5556407535851/10000000000000 : ℝ)^7
        have hw : |(395718663/625000000 : ℝ)|=(395718663/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310049_s1_s1_14 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (267076751/1250000000 : ℝ)*x 0 + (-610745673/2500000000 : ℝ)*x 1 + (118292541/156250000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (267076751/1250000000 : ℝ)^9 ≤ (13747357752687/100000000000000 : ℝ)^7 := by
    have hnat : (267076751 : ℕ)^9*100000000000000^7 ≤ 13747357752687^7*1250000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      267076751 1250000000 13747357752687 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (610745673/2500000000 : ℝ)^9 ≤ (16332042506271/100000000000000 : ℝ)^7 := by
    have hnat : (610745673 : ℕ)^9*100000000000000^7 ≤ 16332042506271^7*2500000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      610745673 2500000000 16332042506271 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (118292541/156250000 : ℝ)^9 ≤ (69920599734693/100000000000000 : ℝ)^7 := by
    have hnat : (118292541 : ℕ)^9*100000000000000^7 ≤ 69920599734693^7*156250000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      118292541 156250000 69920599734693 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(267076751/1250000000 : ℝ), (-610745673/2500000000 : ℝ), (118292541/156250000 : ℝ)] ![(13747357752687/100000000000000 : ℝ), (16332042506271/100000000000000 : ℝ), (69920599734693/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(267076751/1250000000 : ℝ)|^9 ≤ (13747357752687/100000000000000 : ℝ)^7
        have hw : |(267076751/1250000000 : ℝ)|=(267076751/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-610745673/2500000000 : ℝ)|^9 ≤ (16332042506271/100000000000000 : ℝ)^7
        have hw : |(-610745673/2500000000 : ℝ)|=(610745673/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(118292541/156250000 : ℝ)|^9 ≤ (69920599734693/100000000000000 : ℝ)^7
        have hw : |(118292541/156250000 : ℝ)|=(118292541/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310049_s1_s1_15 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (1635163803/2500000000 : ℝ)*x 0 + (1245109093/2500000000 : ℝ)*x 1 + (-331894189/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1635163803/2500000000 : ℝ)^9 ≤ (14483770131961/25000000000000 : ℝ)^7 := by
    have hnat : (1635163803 : ℕ)^9*25000000000000^7 ≤ 14483770131961^7*2500000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1635163803 2500000000 14483770131961 25000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1245109093/2500000000 : ℝ)^9 ≤ (4081054235639/10000000000000 : ℝ)^7 := by
    have hnat : (1245109093 : ℕ)^9*10000000000000^7 ≤ 4081054235639^7*2500000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1245109093 2500000000 4081054235639 10000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (331894189/10000000000 : ℝ)^9 ≤ (627188553921/50000000000000 : ℝ)^7 := by
    have hnat : (331894189 : ℕ)^9*50000000000000^7 ≤ 627188553921^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      331894189 10000000000 627188553921 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1635163803/2500000000 : ℝ), (1245109093/2500000000 : ℝ), (-331894189/10000000000 : ℝ)] ![(14483770131961/25000000000000 : ℝ), (4081054235639/10000000000000 : ℝ), (627188553921/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1635163803/2500000000 : ℝ)|^9 ≤ (14483770131961/25000000000000 : ℝ)^7
        have hw : |(1635163803/2500000000 : ℝ)|=(1635163803/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1245109093/2500000000 : ℝ)|^9 ≤ (4081054235639/10000000000000 : ℝ)^7
        have hw : |(1245109093/2500000000 : ℝ)|=(1245109093/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-331894189/10000000000 : ℝ)|^9 ≤ (627188553921/50000000000000 : ℝ)^7
        have hw : |(-331894189/10000000000 : ℝ)|=(331894189/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310049_s1_s1_18 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (6486361087/10000000000 : ℝ)*x 0 + (2469546829/5000000000 : ℝ)*x 1 + (266554787/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6486361087/10000000000 : ℝ)^9 ≤ (28658744502753/50000000000000 : ℝ)^7 := by
    have hnat : (6486361087 : ℕ)^9*50000000000000^7 ≤ 28658744502753^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6486361087 10000000000 28658744502753 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2469546829/5000000000 : ℝ)^9 ≤ (2018774972989/5000000000000 : ℝ)^7 := by
    have hnat : (2469546829 : ℕ)^9*5000000000000^7 ≤ 2018774972989^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2469546829 5000000000 2018774972989 5000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (266554787/5000000000 : ℝ)^9 ≤ (288376439603/12500000000000 : ℝ)^7 := by
    have hnat : (266554787 : ℕ)^9*12500000000000^7 ≤ 288376439603^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      266554787 5000000000 288376439603 12500000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6486361087/10000000000 : ℝ), (2469546829/5000000000 : ℝ), (266554787/5000000000 : ℝ)] ![(28658744502753/50000000000000 : ℝ), (2018774972989/5000000000000 : ℝ), (288376439603/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6486361087/10000000000 : ℝ)|^9 ≤ (28658744502753/50000000000000 : ℝ)^7
        have hw : |(6486361087/10000000000 : ℝ)|=(6486361087/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2469546829/5000000000 : ℝ)|^9 ≤ (2018774972989/5000000000000 : ℝ)^7
        have hw : |(2469546829/5000000000 : ℝ)|=(2469546829/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(266554787/5000000000 : ℝ)|^9 ≤ (288376439603/12500000000000 : ℝ)^7
        have hw : |(266554787/5000000000 : ℝ)|=(266554787/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310049_s1_s1_19 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (-4573730331/10000000000 : ℝ)*x 0 + (3755539261/10000000000 : ℝ)*x 1 + (1105749457/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4573730331/10000000000 : ℝ)^9 ≤ (36576740327011/100000000000000 : ℝ)^7 := by
    have hnat : (4573730331 : ℕ)^9*100000000000000^7 ≤ 36576740327011^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4573730331 10000000000 36576740327011 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3755539261/10000000000 : ℝ)^9 ≤ (28389000887433/100000000000000 : ℝ)^7 := by
    have hnat : (3755539261 : ℕ)^9*100000000000000^7 ≤ 28389000887433^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3755539261 10000000000 28389000887433 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1105749457/2500000000 : ℝ)^9 ≤ (4379282347521/12500000000000 : ℝ)^7 := by
    have hnat : (1105749457 : ℕ)^9*12500000000000^7 ≤ 4379282347521^7*2500000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1105749457 2500000000 4379282347521 12500000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-4573730331/10000000000 : ℝ), (3755539261/10000000000 : ℝ), (1105749457/2500000000 : ℝ)] ![(36576740327011/100000000000000 : ℝ), (28389000887433/100000000000000 : ℝ), (4379282347521/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-4573730331/10000000000 : ℝ)|^9 ≤ (36576740327011/100000000000000 : ℝ)^7
        have hw : |(-4573730331/10000000000 : ℝ)|=(4573730331/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3755539261/10000000000 : ℝ)|^9 ≤ (28389000887433/100000000000000 : ℝ)^7
        have hw : |(3755539261/10000000000 : ℝ)|=(3755539261/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1105749457/2500000000 : ℝ)|^9 ≤ (4379282347521/12500000000000 : ℝ)^7
        have hw : |(1105749457/2500000000 : ℝ)|=(1105749457/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310049_s1_s1_20 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (971868817/5000000000 : ℝ)*x 0 + (-1381052641/5000000000 : ℝ)*x 1 + (933492393/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (971868817/5000000000 : ℝ)^9 ≤ (12172821560677/100000000000000 : ℝ)^7 := by
    have hnat : (971868817 : ℕ)^9*100000000000000^7 ≤ 12172821560677^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      971868817 5000000000 12172821560677 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1381052641/5000000000 : ℝ)^9 ≤ (382493954231/2000000000000 : ℝ)^7 := by
    have hnat : (1381052641 : ℕ)^9*2000000000000^7 ≤ 382493954231^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1381052641 5000000000 382493954231 2000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (933492393/1250000000 : ℝ)^9 ≤ (34351240357077/50000000000000 : ℝ)^7 := by
    have hnat : (933492393 : ℕ)^9*50000000000000^7 ≤ 34351240357077^7*1250000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      933492393 1250000000 34351240357077 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(971868817/5000000000 : ℝ), (-1381052641/5000000000 : ℝ), (933492393/1250000000 : ℝ)] ![(12172821560677/100000000000000 : ℝ), (382493954231/2000000000000 : ℝ), (34351240357077/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(971868817/5000000000 : ℝ)|^9 ≤ (12172821560677/100000000000000 : ℝ)^7
        have hw : |(971868817/5000000000 : ℝ)|=(971868817/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1381052641/5000000000 : ℝ)|^9 ≤ (382493954231/2000000000000 : ℝ)^7
        have hw : |(-1381052641/5000000000 : ℝ)|=(1381052641/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(933492393/1250000000 : ℝ)|^9 ≤ (34351240357077/50000000000000 : ℝ)^7
        have hw : |(933492393/1250000000 : ℝ)|=(933492393/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310049_s1_s1_21 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (1374167461/2500000000 : ℝ)*x 0 + (1099309559/2000000000 : ℝ)*x 1 + (-1312259309/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1374167461/2500000000 : ℝ)^9 ≤ (5790984768913/12500000000000 : ℝ)^7 := by
    have hnat : (1374167461 : ℕ)^9*12500000000000^7 ≤ 5790984768913^7*2500000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1374167461 2500000000 5790984768913 12500000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1099309559/2000000000 : ℝ)^9 ≤ (46326555577017/100000000000000 : ℝ)^7 := by
    have hnat : (1099309559 : ℕ)^9*100000000000000^7 ≤ 46326555577017^7*2000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1099309559 2000000000 46326555577017 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1312259309/10000000000 : ℝ)^9 ≤ (1836391562761/25000000000000 : ℝ)^7 := by
    have hnat : (1312259309 : ℕ)^9*25000000000000^7 ≤ 1836391562761^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1312259309 10000000000 1836391562761 25000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1374167461/2500000000 : ℝ), (1099309559/2000000000 : ℝ), (-1312259309/10000000000 : ℝ)] ![(5790984768913/12500000000000 : ℝ), (46326555577017/100000000000000 : ℝ), (1836391562761/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1374167461/2500000000 : ℝ)|^9 ≤ (5790984768913/12500000000000 : ℝ)^7
        have hw : |(1374167461/2500000000 : ℝ)|=(1374167461/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1099309559/2000000000 : ℝ)|^9 ≤ (46326555577017/100000000000000 : ℝ)^7
        have hw : |(1099309559/2000000000 : ℝ)|=(1099309559/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1312259309/10000000000 : ℝ)|^9 ≤ (1836391562761/25000000000000 : ℝ)^7
        have hw : |(-1312259309/10000000000 : ℝ)|=(1312259309/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310049_s1_s1_25 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (157442043/400000000 : ℝ)*x 0 + (5630917611/10000000000 : ℝ)*x 1 + (3086206267/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (157442043/400000000 : ℝ)^9 ≤ (7538827365149/25000000000000 : ℝ)^7 := by
    have hnat : (157442043 : ℕ)^9*25000000000000^7 ≤ 7538827365149^7*400000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      157442043 400000000 7538827365149 25000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5630917611/10000000000 : ℝ)^9 ≤ (11946923650099/25000000000000 : ℝ)^7 := by
    have hnat : (5630917611 : ℕ)^9*25000000000000^7 ≤ 11946923650099^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5630917611 10000000000 11946923650099 25000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3086206267/10000000000 : ℝ)^9 ≤ (2205699591601/10000000000000 : ℝ)^7 := by
    have hnat : (3086206267 : ℕ)^9*10000000000000^7 ≤ 2205699591601^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3086206267 10000000000 2205699591601 10000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(157442043/400000000 : ℝ), (5630917611/10000000000 : ℝ), (3086206267/10000000000 : ℝ)] ![(7538827365149/25000000000000 : ℝ), (11946923650099/25000000000000 : ℝ), (2205699591601/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(157442043/400000000 : ℝ)|^9 ≤ (7538827365149/25000000000000 : ℝ)^7
        have hw : |(157442043/400000000 : ℝ)|=(157442043/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5630917611/10000000000 : ℝ)|^9 ≤ (11946923650099/25000000000000 : ℝ)^7
        have hw : |(5630917611/10000000000 : ℝ)|=(5630917611/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3086206267/10000000000 : ℝ)|^9 ≤ (2205699591601/10000000000000 : ℝ)^7
        have hw : |(3086206267/10000000000 : ℝ)|=(3086206267/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c310049_s1 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (161793/100000 : ℝ) (18111/10000 : ℝ) (2431/3125 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, false, true]])
    (hprev0 : (0 : ℝ) ≤ ((81317/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(81317/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(20331/25000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(20331/25000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(20549/100000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(20549/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((1609/3125 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(1609/3125 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(51489/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(51489/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(3229/50000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(3229/50000 : ℝ)*X 1 2) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (2431/3125 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (2431/3125 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (2431/3125 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (2431/3125 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((-1 : ℝ)*(X 0 2+X 2 2)) ∧ ((-1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((-1 : ℝ)*pair X 1 2) ∧ ((-1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (2431/3125 : ℝ)*P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (2431/3125 : ℝ)*P 2 ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((-1 : ℝ)*(X 0 1+X 1 1)) ∧ ((-1 : ℝ)*(X 0 1+X 1 1)) ≤ ((-1 : ℝ)*(X 0 0+X 1 0)) ∧ ((-1 : ℝ)*(X 0 0+X 1 0)) ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((-1 : ℝ)*pair X 2 1) ∧ ((-1 : ℝ)*pair X 2 1) ≤ ((-1 : ℝ)*pair X 2 0) ∧ ((-1 : ℝ)*pair X 2 0) ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base5 : ((1 : ℝ)*N 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 2]
  have base16 : ((-1 : ℝ)*X 1 1+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 1).1]
  have base21 : ((1 : ℝ)*X 2 0+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 0).2]
  have base23 : ((1 : ℝ)*X 2 1+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 1).2]
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
  have base49 : ((1 : ℝ)*X 0 2+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.1]
  have base59 : ((1 : ℝ)*X 0 1+(1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
    linarith only [order2.1]
  have base60 : ((1 : ℝ)*X 0 0+(-1 : ℝ)*X 0 1+(1 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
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
  have s1_pow0 : (81317/100000 : ℝ) ^ (35/8 : ℝ) ≤ (40461632148426523709/100000000000000000000 : ℝ) := by
    have hpowers : (81317/100000 : ℝ)^35 ≤ (40461632148426523709/100000000000000000000 : ℝ)^8 := by
      have hnat : (81317 : ℕ)^35*100000000000000000000^8 ≤ 40461632148426523709^8*100000^35 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        81317 100000 40461632148426523709 100000000000000000000 35 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (81317/100000 : ℝ)) (X := (40461632148426523709/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 35 8 (by norm_num) hpowers
    exact h
  have s1_corner0a : (140461632148426523709/100000000000000000000 : ℝ) ≤ (2701888889046507/2500000000000000 : ℝ) ^ (35/8 : ℝ) := by
    have hpowers : (140461632148426523709/100000000000000000000 : ℝ)^8 ≤ (2701888889046507/2500000000000000 : ℝ)^35 := by
      have hnat : (140461632148426523709 : ℕ)^8*2500000000000000^35 ≤ 2701888889046507^35*100000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        140461632148426523709 100000000000000000000 2701888889046507 2500000000000000 8 35 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2701888889046507/2500000000000000 : ℝ)) (X := (140461632148426523709/100000000000000000000 : ℝ)) (by norm_num) 35 8 (by norm_num) hpowers
    exact h
  have s1_corner0b : (90461632148426523709/50000000000000000000 : ℝ) ≤ (11451328314521957/10000000000000000 : ℝ) ^ (35/8 : ℝ) := by
    have hpowers : (90461632148426523709/50000000000000000000 : ℝ)^8 ≤ (11451328314521957/10000000000000000 : ℝ)^35 := by
      have hnat : (90461632148426523709 : ℕ)^8*10000000000000000^35 ≤ 11451328314521957^35*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        90461632148426523709 50000000000000000000 11451328314521957 10000000000000000 8 35 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11451328314521957/10000000000000000 : ℝ)) (X := (90461632148426523709/50000000000000000000 : ℝ)) (by norm_num) 35 8 (by norm_num) hpowers
    exact h
  have major_s1_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(201888889046507/2032925000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(643772758335929/8131700000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (35/8 : ℝ)) (rho := (81317/100000 : ℝ)) (alpha := (201888889046507/2032925000000000 : ℝ)) (beta := (643772758335929/8131700000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow0,s1_corner0a]) (by linarith only [s1_pow0,s1_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, false, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (81317/100000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(201888889046507/2032925000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(643772758335929/8131700000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow1 : (20331/25000 : ℝ) ^ (35/8 : ℝ) ≤ (40476872719277713781/100000000000000000000 : ℝ) := by
    have hpowers : (20331/25000 : ℝ)^35 ≤ (40476872719277713781/100000000000000000000 : ℝ)^8 := by
      have hnat : (20331 : ℕ)^35*100000000000000000000^8 ≤ 40476872719277713781^8*25000^35 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        20331 25000 40476872719277713781 100000000000000000000 35 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (20331/25000 : ℝ)) (X := (40476872719277713781/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 35 8 (by norm_num) hpowers
    exact h
  have s1_corner1a : (140476872719277713781/100000000000000000000 : ℝ) ≤ (10807823580854823/10000000000000000 : ℝ) ^ (35/8 : ℝ) := by
    have hpowers : (140476872719277713781/100000000000000000000 : ℝ)^8 ≤ (10807823580854823/10000000000000000 : ℝ)^35 := by
      have hnat : (140476872719277713781 : ℕ)^8*10000000000000000^35 ≤ 10807823580854823^35*100000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        140476872719277713781 100000000000000000000 10807823580854823 10000000000000000 8 35 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10807823580854823/10000000000000000 : ℝ)) (X := (140476872719277713781/100000000000000000000 : ℝ)) (by norm_num) 35 8 (by norm_num) hpowers
    exact h
  have s1_corner1b : (90476872719277713781/50000000000000000000 : ℝ) ≤ (11451769261533817/10000000000000000 : ℝ) ^ (35/8 : ℝ) := by
    have hpowers : (90476872719277713781/50000000000000000000 : ℝ)^8 ≤ (11451769261533817/10000000000000000 : ℝ)^35 := by
      have hnat : (90476872719277713781 : ℕ)^8*10000000000000000^35 ≤ 11451769261533817^35*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        90476872719277713781 50000000000000000000 11451769261533817 10000000000000000 8 35 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11451769261533817/10000000000000000 : ℝ)) (X := (90476872719277713781/50000000000000000000 : ℝ)) (by norm_num) 35 8 (by norm_num) hpowers
    exact h
  have major_s1_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(807823580854823/8132400000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(321972840339497/4066200000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (35/8 : ℝ)) (rho := (20331/25000 : ℝ)) (alpha := (807823580854823/8132400000000000 : ℝ)) (beta := (321972840339497/4066200000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow1,s1_corner1a]) (by linarith only [s1_pow1,s1_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, false, true]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (20331/25000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(807823580854823/8132400000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(321972840339497/4066200000000000 : ℝ)*((-1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow2 : (20549/100000 : ℝ) ^ (35/8 : ℝ) ≤ (19701045490180949/20000000000000000000 : ℝ) := by
    have hpowers : (20549/100000 : ℝ)^35 ≤ (19701045490180949/20000000000000000000 : ℝ)^8 := by
      have hnat : (20549 : ℕ)^35*20000000000000000000^8 ≤ 19701045490180949^8*100000^35 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        20549 100000 19701045490180949 20000000000000000000 35 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (20549/100000 : ℝ)) (X := (19701045490180949/20000000000000000000 : ℝ)) (by norm_num) (by norm_num) 35 8 (by norm_num) hpowers
    exact h
  have s1_corner2a : (20019701045490180949/20000000000000000000 : ℝ) ≤ (10002250693080433/10000000000000000 : ℝ) ^ (35/8 : ℝ) := by
    have hpowers : (20019701045490180949/20000000000000000000 : ℝ)^8 ≤ (10002250693080433/10000000000000000 : ℝ)^35 := by
      have hnat : (20019701045490180949 : ℕ)^8*10000000000000000^35 ≤ 10002250693080433^35*20000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        20019701045490180949 20000000000000000000 10002250693080433 10000000000000000 8 35 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10002250693080433/10000000000000000 : ℝ)) (X := (20019701045490180949/20000000000000000000 : ℝ)) (by norm_num) 35 8 (by norm_num) hpowers
    exact h
  have s1_corner2b : (10019701045490180949/10000000000000000000 : ℝ) ≤ (2501124919548991/2500000000000000 : ℝ) ^ (35/8 : ℝ) := by
    have hpowers : (10019701045490180949/10000000000000000000 : ℝ)^8 ≤ (2501124919548991/2500000000000000 : ℝ)^35 := by
      have hnat : (10019701045490180949 : ℕ)^8*2500000000000000^35 ≤ 2501124919548991^35*10000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10019701045490180949 10000000000000000000 2501124919548991 2500000000000000 8 35 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2501124919548991/2500000000000000 : ℝ)) (X := (10019701045490180949/10000000000000000000 : ℝ)) (by norm_num) 35 8 (by norm_num) hpowers
    exact h
  have major_s1_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(2250693080433/2054900000000000 : ℝ)*((-1 : ℝ)*(X 0 0+X 1 0))+(2248985115531/2054900000000000 : ℝ)*((-1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (35/8 : ℝ)) (rho := (20549/100000 : ℝ)) (alpha := (2250693080433/2054900000000000 : ℝ)) (beta := (2248985115531/2054900000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow2,s1_corner2a]) (by linarith only [s1_pow2,s1_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, false, true]] hX 2 (by
        change ((-1 : ℝ)*pair X 2 0) ≤ (20549/100000 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(2250693080433/2054900000000000 : ℝ)*((-1 : ℝ)*pair X 2 0)+(2248985115531/2054900000000000 : ℝ)*((-1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s1_0 : ((-3664792243/10000000000 : ℝ)*X 0 0+(1832445709/5000000000 : ℝ)*X 0 1+(2685886663/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c310049_s1_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_1 : ((2774037499/10000000000 : ℝ)*X 1 0+(-2774112569/10000000000 : ℝ)*X 1 1+(1713708253/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c310049_s1_s1_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_2 : ((2764908823/5000000000 : ℝ)*X 2 0+(2764847449/5000000000 : ℝ)*X 2 1+(-75701337/625000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c310049_s1_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_6 : ((2635777787/5000000000 : ℝ)*X 0 0+(2635719279/5000000000 : ℝ)*X 0 1+(60829993/312500000 : ℝ)*X 0 2+(2635777787/5000000000 : ℝ)*X 1 0+(2635719279/5000000000 : ℝ)*X 1 1+(60829993/312500000 : ℝ)*X 1 2+(2635777787/5000000000 : ℝ)*X 2 0+(2635719279/5000000000 : ℝ)*X 2 1+(60829993/312500000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c310049_s1_s1_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_7 : ((-3309130893/10000000000 : ℝ)*X 0 0+(1447161493/5000000000 : ℝ)*X 0 1+(6331499603/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c310049_s1_s1_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_8 : ((1221454973/5000000000 : ℝ)*X 1 0+(-106834251/500000000 : ℝ)*X 1 1+(473170363/625000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c310049_s1_s1_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_9 : ((498056677/1000000000 : ℝ)*X 2 0+(6540534701/10000000000 : ℝ)*X 2 1+(-82973477/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c310049_s1_s1_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_12 : ((49392229/100000000 : ℝ)*X 0 0+(3243120739/5000000000 : ℝ)*X 0 1+(66638709/1250000000 : ℝ)*X 0 2+(49392229/100000000 : ℝ)*X 1 0+(3243120739/5000000000 : ℝ)*X 1 1+(66638709/1250000000 : ℝ)*X 1 2+(49392229/100000000 : ℝ)*X 2 0+(3243120739/5000000000 : ℝ)*X 2 1+(66638709/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c310049_s1_s1_12 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_13 : ((-723556133/2500000000 : ℝ)*X 0 0+(103413339/312500000 : ℝ)*X 0 1+(395718663/625000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c310049_s1_s1_13 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_14 : ((267076751/1250000000 : ℝ)*X 1 0+(-610745673/2500000000 : ℝ)*X 1 1+(118292541/156250000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c310049_s1_s1_14 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_15 : ((1635163803/2500000000 : ℝ)*X 2 0+(1245109093/2500000000 : ℝ)*X 2 1+(-331894189/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c310049_s1_s1_15 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_18 : ((6486361087/10000000000 : ℝ)*X 0 0+(2469546829/5000000000 : ℝ)*X 0 1+(266554787/5000000000 : ℝ)*X 0 2+(6486361087/10000000000 : ℝ)*X 1 0+(2469546829/5000000000 : ℝ)*X 1 1+(266554787/5000000000 : ℝ)*X 1 2+(6486361087/10000000000 : ℝ)*X 2 0+(2469546829/5000000000 : ℝ)*X 2 1+(266554787/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c310049_s1_s1_18 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_19 : ((-4573730331/10000000000 : ℝ)*X 0 0+(3755539261/10000000000 : ℝ)*X 0 1+(1105749457/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c310049_s1_s1_19 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_20 : ((971868817/5000000000 : ℝ)*X 1 0+(-1381052641/5000000000 : ℝ)*X 1 1+(933492393/1250000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c310049_s1_s1_20 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_21 : ((1374167461/2500000000 : ℝ)*X 2 0+(1099309559/2000000000 : ℝ)*X 2 1+(-1312259309/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c310049_s1_s1_21 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_25 : ((157442043/400000000 : ℝ)*X 0 0+(5630917611/10000000000 : ℝ)*X 0 1+(3086206267/10000000000 : ℝ)*X 0 2+(157442043/400000000 : ℝ)*X 1 0+(5630917611/10000000000 : ℝ)*X 1 1+(3086206267/10000000000 : ℝ)*X 1 2+(157442043/400000000 : ℝ)*X 2 0+(5630917611/10000000000 : ℝ)*X 2 1+(3086206267/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c310049_s1_s1_25 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s1_0 : (0 : ℝ) ≤ ((1609/3125 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(1609/3125 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (8906885823782333578758916723337/754950134309400000000000000000000000 : ℝ) := by norm_num
    linear_combination (1110379/100000000000 : ℝ)*(base23) + (1121571/500000000000 : ℝ)*(base39) + (62793217901/1000000000000 : ℝ)*(base49) + (2182071063799/1000000000000 : ℝ)*(base59) + (304532763783/250000000000 : ℝ)*(base60) + (4867561741711/1000000000000 : ℝ)*(major_s1_0) + (4867561741711/1000000000000 : ℝ)*(major_s1_1) + (4867561741711/1000000000000 : ℝ)*(major_s1_2) + (53811963411/8000000000 : ℝ)*(sp_s1_7) + (3363303799623/500000000000 : ℝ)*(sp_s1_8) + (210206140483/31250000000 : ℝ)*(sp_s1_9) + (3008497647247/1000000000000 : ℝ)*(sp_s1_12) + (112172871/1000000000000 : ℝ)*(sp_s1_13) + (7152133/500000000000 : ℝ)*(sp_s1_25) + (3008511951513/1000000000000 : ℝ)*(f.failure) + (3363303799623/500000000000 : ℝ)*(f.sum) + (16192504441554801379/33422537520000000000000000000000 : ℝ)*base62 + (1296143539020959/2054900000000000000000000000 : ℝ)*base65 + (937385170113253/4066200000000000000000000000 : ℝ)*base67 + (896309161124203/2054900000000000000000000000 : ℝ)*base68 + (19840261502508596047/33419660660000000000000000000000 : ℝ)*base71 + (401558149680939/8131700000000000000000000000 : ℝ)*base73 + (155643074636647/8132400000000000000000000000 : ℝ)*base74 + (410350146878063/2032925000000000000000000000 : ℝ)*base76 + (86721597976232203919/330651185400000000000000000000000 : ℝ)*base79 + (42809/100000000000000000 : ℝ)*base87 + (42809/100000000000000000 : ℝ)*base89 + (42809/100000000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s1_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(51489/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(51489/100000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (2064810763853521188746102741617/150990026861880000000000000000000000 : ℝ) := by norm_num
    linear_combination (381577/25000000000 : ℝ)*(base21) + (3278397/1000000000000 : ℝ)*(base39) + (62790997921/1000000000000 : ℝ)*(base49) + (16476749101/7812500000 : ℝ)*(base59) + (1473593548623/1000000000000 : ℝ)*(base60) + (4867590051993/1000000000000 : ℝ)*(major_s1_0) + (4867590051993/1000000000000 : ℝ)*(major_s1_1) + (4867590051993/1000000000000 : ℝ)*(major_s1_2) + (10374849/200000000000 : ℝ)*(sp_s1_6) + (194689843/1000000000000 : ℝ)*(sp_s1_8) + (6726646096247/1000000000000 : ℝ)*(sp_s1_13) + (1681612851601/250000000000 : ℝ)*(sp_s1_14) + (6726630833167/1000000000000 : ℝ)*(sp_s1_15) + (3008477575109/1000000000000 : ℝ)*(sp_s1_18) + (1504264724677/500000000000 : ℝ)*(f.failure) + (6726646096247/1000000000000 : ℝ)*(f.sum) + (5570511749816318839/11140845840000000000000000000000 : ℝ)*base62 + (463065980918403/2054900000000000000000000000 : ℝ)*base64 + (59221159097987/1355400000000000000000000000 : ℝ)*base66 + (1370181936471239/2054900000000000000000000000 : ℝ)*base68 + (880459158107349327/33419660660000000000000000000000 : ℝ)*base70 + (2933633421418923/8131700000000000000000000000 : ℝ)*base72 + (1226667331490947/2710800000000000000000000000 : ℝ)*base74 + (207374977239679/2032925000000000000000000000 : ℝ)*base76 + (8838607051052418479/110217061800000000000000000000000 : ℝ)*base79 + (15861/50000000000000000 : ℝ)*base87 + (15861/50000000000000000 : ℝ)*base89 + (15861/50000000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s1_2 : (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(3229/50000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(3229/50000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (1320228591641915807120588317697/83883348256600000000000000000000000 : ℝ) := by norm_num
    linear_combination (423168731443/500000000000 : ℝ)*(base5) + (4725967/1000000000000 : ℝ)*(base16) + (35934994039/100000000000 : ℝ)*(base49) + (657160440797/1000000000000 : ℝ)*(base59) + (1369314771327/1000000000000 : ℝ)*(major_s1_0) + (1369314771327/1000000000000 : ℝ)*(major_s1_1) + (1369314771327/1000000000000 : ℝ)*(major_s1_2) + (3613709/500000000000 : ℝ)*(sp_s1_0) + (60124321/1000000000000 : ℝ)*(sp_s1_1) + (870653573/1000000000000 : ℝ)*(sp_s1_2) + (1221/500000000000 : ℝ)*(sp_s1_9) + (94613980303/50000000000 : ℝ)*(sp_s1_19) + (189222198319/100000000000 : ℝ)*(sp_s1_20) + (2737753640349/1000000000000 : ℝ)*(sp_s1_21) + (423168731443/500000000000 : ℝ)*(f.failure) + (946143416739/500000000000 : ℝ)*(f.sum) + (8855337733573409/1237871760000000000000000000000 : ℝ)*base62 + (488663669887797/2054900000000000000000000000 : ℝ)*base64 + (45238641920677/150600000000000000000000000 : ℝ)*base66 + (658294569102701/2054900000000000000000000000 : ℝ)*base68 + (3230759683144968057/33419660660000000000000000000000 : ℝ)*base71 + (2479379449864257/8131700000000000000000000000 : ℝ)*base72 + (86183805767957/301200000000000000000000000 : ℝ)*base74 + (1241078789444257/4065850000000000000000000000 : ℝ)*base76 + (840274788261461591/12246340200000000000000000000000 : ℝ)*base78 + (7299/50000000000000000 : ℝ)*base87 + (7299/50000000000000000 : ℝ)*base89 + (7299/50000000000000000 : ℝ)*base91 + hcertificate_margin
  exact ⟨ratio_s1_0,ratio_s1_1,ratio_s1_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (161793/100000 : ℝ) (18111/10000 : ℝ) (2431/3125 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, false, true]])
    (hprev0 : (0 : ℝ) ≤ ((81317/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(81317/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(20331/25000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(20331/25000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(20549/100000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(20549/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((1609/3125 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(1609/3125 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(51489/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(51489/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(3229/50000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(3229/50000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c310049_s1 p hpa hpb X hX hprev0

#print axioms solution

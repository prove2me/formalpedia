-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c304062_s3
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T16:48:31.076163+00:00
-- url     : https://prove2.me/submissions/93079499-5792-402f-866b-30e947b43fb8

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
theorem collision_support_c304062_s3_s3_0 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (-679237391/5000000000 : ℝ)*x 0 + (4992114713/10000000000 : ℝ)*x 1 + (-6150304411/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (679237391/5000000000 : ℝ)^133 ≤ (7217301596163/100000000000000 : ℝ)^101 := by
    have hnat : (679237391 : ℕ)^133*100000000000000^101 ≤ 7217301596163^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      679237391 5000000000 7217301596163 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4992114713/10000000000 : ℝ)^133 ≤ (40058210514239/100000000000000 : ℝ)^101 := by
    have hnat : (4992114713 : ℕ)^133*100000000000000^101 ≤ 40058210514239^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4992114713 10000000000 40058210514239 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6150304411/10000000000 : ℝ)^133 ≤ (52724487875639/100000000000000 : ℝ)^101 := by
    have hnat : (6150304411 : ℕ)^133*100000000000000^101 ≤ 52724487875639^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6150304411 10000000000 52724487875639 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-679237391/5000000000 : ℝ), (4992114713/10000000000 : ℝ), (-6150304411/10000000000 : ℝ)] ![(7217301596163/100000000000000 : ℝ), (40058210514239/100000000000000 : ℝ), (52724487875639/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-679237391/5000000000 : ℝ)|^133 ≤ (7217301596163/100000000000000 : ℝ)^101
        have hw : |(-679237391/5000000000 : ℝ)|=(679237391/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4992114713/10000000000 : ℝ)|^133 ≤ (40058210514239/100000000000000 : ℝ)^101
        have hw : |(4992114713/10000000000 : ℝ)|=(4992114713/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-6150304411/10000000000 : ℝ)|^133 ≤ (52724487875639/100000000000000 : ℝ)^101
        have hw : |(-6150304411/10000000000 : ℝ)|=(6150304411/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304062_s3_s3_1 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (2497978587/5000000000 : ℝ)*x 0 + (-84821267/625000000 : ℝ)*x 1 + (-6147534021/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2497978587/5000000000 : ℝ)^133 ≤ (40098817398361/100000000000000 : ℝ)^101 := by
    have hnat : (2497978587 : ℕ)^133*100000000000000^101 ≤ 40098817398361^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2497978587 5000000000 40098817398361 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (84821267/625000000 : ℝ)^133 ≤ (3603983368533/50000000000000 : ℝ)^101 := by
    have hnat : (84821267 : ℕ)^133*50000000000000^101 ≤ 3603983368533^101*625000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      84821267 625000000 3603983368533 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6147534021/10000000000 : ℝ)^133 ≤ (2107728634207/4000000000000 : ℝ)^101 := by
    have hnat : (6147534021 : ℕ)^133*4000000000000^101 ≤ 2107728634207^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6147534021 10000000000 2107728634207 4000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2497978587/5000000000 : ℝ), (-84821267/625000000 : ℝ), (-6147534021/10000000000 : ℝ)] ![(40098817398361/100000000000000 : ℝ), (3603983368533/50000000000000 : ℝ), (2107728634207/4000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2497978587/5000000000 : ℝ)|^133 ≤ (40098817398361/100000000000000 : ℝ)^101
        have hw : |(2497978587/5000000000 : ℝ)|=(2497978587/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-84821267/625000000 : ℝ)|^133 ≤ (3603983368533/50000000000000 : ℝ)^101
        have hw : |(-84821267/625000000 : ℝ)|=(84821267/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-6147534021/10000000000 : ℝ)|^133 ≤ (2107728634207/4000000000000 : ℝ)^101
        have hw : |(-6147534021/10000000000 : ℝ)|=(6147534021/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304062_s3_s3_2 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (84322981/156250000 : ℝ)*x 0 + (2730729351/5000000000 : ℝ)*x 1 + (904458667/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (84322981/156250000 : ℝ)^133 ≤ (11096727980811/25000000000000 : ℝ)^101 := by
    have hnat : (84322981 : ℕ)^133*25000000000000^101 ≤ 11096727980811^101*156250000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      84322981 156250000 11096727980811 25000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2730729351/5000000000 : ℝ)^133 ≤ (45089945739137/100000000000000 : ℝ)^101 := by
    have hnat : (2730729351 : ℕ)^133*100000000000000^101 ≤ 45089945739137^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2730729351 5000000000 45089945739137 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (904458667/5000000000 : ℝ)^133 ≤ (10523142312213/100000000000000 : ℝ)^101 := by
    have hnat : (904458667 : ℕ)^133*100000000000000^101 ≤ 10523142312213^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      904458667 5000000000 10523142312213 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(84322981/156250000 : ℝ), (2730729351/5000000000 : ℝ), (904458667/5000000000 : ℝ)] ![(11096727980811/25000000000000 : ℝ), (45089945739137/100000000000000 : ℝ), (10523142312213/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(84322981/156250000 : ℝ)|^133 ≤ (11096727980811/25000000000000 : ℝ)^101
        have hw : |(84322981/156250000 : ℝ)|=(84322981/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2730729351/5000000000 : ℝ)|^133 ≤ (45089945739137/100000000000000 : ℝ)^101
        have hw : |(2730729351/5000000000 : ℝ)|=(2730729351/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(904458667/5000000000 : ℝ)|^133 ≤ (10523142312213/100000000000000 : ℝ)^101
        have hw : |(904458667/5000000000 : ℝ)|=(904458667/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304062_s3_s3_7 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (-1532596981/10000000000 : ℝ)*x 0 + (2988082163/10000000000 : ℝ)*x 1 + (-482698151/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1532596981/10000000000 : ℝ)^133 ≤ (8459520302357/100000000000000 : ℝ)^101 := by
    have hnat : (1532596981 : ℕ)^133*100000000000000^101 ≤ 8459520302357^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1532596981 10000000000 8459520302357 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2988082163/10000000000 : ℝ)^133 ≤ (5094719494903/25000000000000 : ℝ)^101 := by
    have hnat : (2988082163 : ℕ)^133*25000000000000^101 ≤ 5094719494903^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2988082163 10000000000 5094719494903 25000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (482698151/625000000 : ℝ)^133 ≤ (35580800854783/50000000000000 : ℝ)^101 := by
    have hnat : (482698151 : ℕ)^133*50000000000000^101 ≤ 35580800854783^101*625000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      482698151 625000000 35580800854783 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1532596981/10000000000 : ℝ), (2988082163/10000000000 : ℝ), (-482698151/625000000 : ℝ)] ![(8459520302357/100000000000000 : ℝ), (5094719494903/25000000000000 : ℝ), (35580800854783/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1532596981/10000000000 : ℝ)|^133 ≤ (8459520302357/100000000000000 : ℝ)^101
        have hw : |(-1532596981/10000000000 : ℝ)|=(1532596981/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2988082163/10000000000 : ℝ)|^133 ≤ (5094719494903/25000000000000 : ℝ)^101
        have hw : |(2988082163/10000000000 : ℝ)|=(2988082163/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-482698151/625000000 : ℝ)|^133 ≤ (35580800854783/50000000000000 : ℝ)^101
        have hw : |(-482698151/625000000 : ℝ)|=(482698151/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304062_s3_s3_8 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (420082371/1250000000 : ℝ)*x 0 + (-520916817/5000000000 : ℝ)*x 1 + (-7719911689/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (420082371/1250000000 : ℝ)^133 ≤ (2973655924757/12500000000000 : ℝ)^101 := by
    have hnat : (420082371 : ℕ)^133*12500000000000^101 ≤ 2973655924757^101*1250000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      420082371 1250000000 2973655924757 12500000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (520916817/5000000000 : ℝ)^133 ≤ (5088687477493/100000000000000 : ℝ)^101 := by
    have hnat : (520916817 : ℕ)^133*100000000000000^101 ≤ 5088687477493^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      520916817 5000000000 5088687477493 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (7719911689/10000000000 : ℝ)^133 ≤ (71122065110381/100000000000000 : ℝ)^101 := by
    have hnat : (7719911689 : ℕ)^133*100000000000000^101 ≤ 71122065110381^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7719911689 10000000000 71122065110381 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(420082371/1250000000 : ℝ), (-520916817/5000000000 : ℝ), (-7719911689/10000000000 : ℝ)] ![(2973655924757/12500000000000 : ℝ), (5088687477493/100000000000000 : ℝ), (71122065110381/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(420082371/1250000000 : ℝ)|^133 ≤ (2973655924757/12500000000000 : ℝ)^101
        have hw : |(420082371/1250000000 : ℝ)|=(420082371/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-520916817/5000000000 : ℝ)|^133 ≤ (5088687477493/100000000000000 : ℝ)^101
        have hw : |(-520916817/5000000000 : ℝ)|=(520916817/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-7719911689/10000000000 : ℝ)|^133 ≤ (71122065110381/100000000000000 : ℝ)^101
        have hw : |(-7719911689/10000000000 : ℝ)|=(7719911689/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304062_s3_s3_9 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (3734018303/10000000000 : ℝ)*x 0 + (7076958053/10000000000 : ℝ)*x 1 + (819671511/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3734018303/10000000000 : ℝ)^133 ≤ (2732929222979/10000000000000 : ℝ)^101 := by
    have hnat : (3734018303 : ℕ)^133*10000000000000^101 ≤ 2732929222979^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3734018303 10000000000 2732929222979 10000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (7076958053/10000000000 : ℝ)^133 ≤ (63426869048139/100000000000000 : ℝ)^101 := by
    have hnat : (7076958053 : ℕ)^133*100000000000000^101 ≤ 63426869048139^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7076958053 10000000000 63426869048139 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (819671511/5000000000 : ℝ)^133 ≤ (4621919351799/50000000000000 : ℝ)^101 := by
    have hnat : (819671511 : ℕ)^133*50000000000000^101 ≤ 4621919351799^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      819671511 5000000000 4621919351799 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3734018303/10000000000 : ℝ), (7076958053/10000000000 : ℝ), (819671511/5000000000 : ℝ)] ![(2732929222979/10000000000000 : ℝ), (63426869048139/100000000000000 : ℝ), (4621919351799/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3734018303/10000000000 : ℝ)|^133 ≤ (2732929222979/10000000000000 : ℝ)^101
        have hw : |(3734018303/10000000000 : ℝ)|=(3734018303/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(7076958053/10000000000 : ℝ)|^133 ≤ (63426869048139/100000000000000 : ℝ)^101
        have hw : |(7076958053/10000000000 : ℝ)|=(7076958053/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(819671511/5000000000 : ℝ)|^133 ≤ (4621919351799/50000000000000 : ℝ)^101
        have hw : |(819671511/5000000000 : ℝ)|=(819671511/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304062_s3_s3_13 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (4141823303/10000000000 : ℝ)*x 0 + (7517233877/10000000000 : ℝ)*x 1 + (-165217/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4141823303/10000000000 : ℝ)^133 ≤ (1566302825931/5000000000000 : ℝ)^101 := by
    have hnat : (4141823303 : ℕ)^133*5000000000000^101 ≤ 1566302825931^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4141823303 10000000000 1566302825931 5000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (7517233877/10000000000 : ℝ)^133 ≤ (68673523308453/100000000000000 : ℝ)^101 := by
    have hnat : (7517233877 : ℕ)^133*100000000000000^101 ≤ 68673523308453^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7517233877 10000000000 68673523308453 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (165217/2000000000 : ℝ)^133 ≤ (420154299/100000000000000 : ℝ)^101 := by
    have hnat : (165217 : ℕ)^133*100000000000000^101 ≤ 420154299^101*2000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      165217 2000000000 420154299 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4141823303/10000000000 : ℝ), (7517233877/10000000000 : ℝ), (-165217/2000000000 : ℝ)] ![(1566302825931/5000000000000 : ℝ), (68673523308453/100000000000000 : ℝ), (420154299/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4141823303/10000000000 : ℝ)|^133 ≤ (1566302825931/5000000000000 : ℝ)^101
        have hw : |(4141823303/10000000000 : ℝ)|=(4141823303/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(7517233877/10000000000 : ℝ)|^133 ≤ (68673523308453/100000000000000 : ℝ)^101
        have hw : |(7517233877/10000000000 : ℝ)|=(7517233877/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-165217/2000000000 : ℝ)|^133 ≤ (420154299/100000000000000 : ℝ)^101
        have hw : |(-165217/2000000000 : ℝ)|=(165217/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304062_s3_s3_14 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (-1027069531/10000000000 : ℝ)*x 0 + (3322975499/10000000000 : ℝ)*x 1 + (-7756596833/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1027069531/10000000000 : ℝ)^133 ≤ (2496970235233/50000000000000 : ℝ)^101 := by
    have hnat : (1027069531 : ℕ)^133*50000000000000^101 ≤ 2496970235233^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1027069531 10000000000 2496970235233 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3322975499/10000000000 : ℝ)^133 ≤ (11719302963177/50000000000000 : ℝ)^101 := by
    have hnat : (3322975499 : ℕ)^133*50000000000000^101 ≤ 11719302963177^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3322975499 10000000000 11719302963177 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (7756596833/10000000000 : ℝ)^133 ≤ (71567453590743/100000000000000 : ℝ)^101 := by
    have hnat : (7756596833 : ℕ)^133*100000000000000^101 ≤ 71567453590743^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7756596833 10000000000 71567453590743 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1027069531/10000000000 : ℝ), (3322975499/10000000000 : ℝ), (-7756596833/10000000000 : ℝ)] ![(2496970235233/50000000000000 : ℝ), (11719302963177/50000000000000 : ℝ), (71567453590743/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1027069531/10000000000 : ℝ)|^133 ≤ (2496970235233/50000000000000 : ℝ)^101
        have hw : |(-1027069531/10000000000 : ℝ)|=(1027069531/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3322975499/10000000000 : ℝ)|^133 ≤ (11719302963177/50000000000000 : ℝ)^101
        have hw : |(3322975499/10000000000 : ℝ)|=(3322975499/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-7756596833/10000000000 : ℝ)|^133 ≤ (71567453590743/100000000000000 : ℝ)^101
        have hw : |(-7756596833/10000000000 : ℝ)|=(7756596833/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304062_s3_s3_15 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (1475872701/5000000000 : ℝ)*x 0 + (-1527037819/10000000000 : ℝ)*x 1 + (-7753323923/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1475872701/5000000000 : ℝ)^133 ≤ (1253323310683/6250000000000 : ℝ)^101 := by
    have hnat : (1475872701 : ℕ)^133*6250000000000^101 ≤ 1253323310683^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1475872701 5000000000 1253323310683 6250000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1527037819/10000000000 : ℝ)^133 ≤ (8419136469441/100000000000000 : ℝ)^101 := by
    have hnat : (1527037819 : ℕ)^133*100000000000000^101 ≤ 8419136469441^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1527037819 10000000000 8419136469441 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (7753323923/10000000000 : ℝ)^133 ≤ (71527690544979/100000000000000 : ℝ)^101 := by
    have hnat : (7753323923 : ℕ)^133*100000000000000^101 ≤ 71527690544979^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7753323923 10000000000 71527690544979 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1475872701/5000000000 : ℝ), (-1527037819/10000000000 : ℝ), (-7753323923/10000000000 : ℝ)] ![(1253323310683/6250000000000 : ℝ), (8419136469441/100000000000000 : ℝ), (71527690544979/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1475872701/5000000000 : ℝ)|^133 ≤ (1253323310683/6250000000000 : ℝ)^101
        have hw : |(1475872701/5000000000 : ℝ)|=(1475872701/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1527037819/10000000000 : ℝ)|^133 ≤ (8419136469441/100000000000000 : ℝ)^101
        have hw : |(-1527037819/10000000000 : ℝ)|=(1527037819/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-7753323923/10000000000 : ℝ)|^133 ≤ (71527690544979/100000000000000 : ℝ)^101
        have hw : |(-7753323923/10000000000 : ℝ)|=(7753323923/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304062_s3_s3_16 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (6953933529/10000000000 : ℝ)*x 0 + (3877491747/10000000000 : ℝ)*x 1 + (411746699/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6953933529/10000000000 : ℝ)^133 ≤ (2479157745607/4000000000000 : ℝ)^101 := by
    have hnat : (6953933529 : ℕ)^133*4000000000000^101 ≤ 2479157745607^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6953933529 10000000000 2479157745607 4000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3877491747/10000000000 : ℝ)^133 ≤ (2872041860689/10000000000000 : ℝ)^101 := by
    have hnat : (3877491747 : ℕ)^133*10000000000000^101 ≤ 2872041860689^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3877491747 10000000000 2872041860689 10000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (411746699/2500000000 : ℝ)^133 ≤ (4650318869451/50000000000000 : ℝ)^101 := by
    have hnat : (411746699 : ℕ)^133*50000000000000^101 ≤ 4650318869451^101*2500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      411746699 2500000000 4650318869451 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6953933529/10000000000 : ℝ), (3877491747/10000000000 : ℝ), (411746699/2500000000 : ℝ)] ![(2479157745607/4000000000000 : ℝ), (2872041860689/10000000000000 : ℝ), (4650318869451/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6953933529/10000000000 : ℝ)|^133 ≤ (2479157745607/4000000000000 : ℝ)^101
        have hw : |(6953933529/10000000000 : ℝ)|=(6953933529/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3877491747/10000000000 : ℝ)|^133 ≤ (2872041860689/10000000000000 : ℝ)^101
        have hw : |(3877491747/10000000000 : ℝ)|=(3877491747/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(411746699/2500000000 : ℝ)|^133 ≤ (4650318869451/50000000000000 : ℝ)^101
        have hw : |(411746699/2500000000 : ℝ)|=(411746699/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304062_s3_s3_20 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (1545700601/2000000000 : ℝ)*x 0 + (3882867423/10000000000 : ℝ)*x 1 + (-345111/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1545700601/2000000000 : ℝ)^133 ≤ (35613155450251/50000000000000 : ℝ)^101 := by
    have hnat : (1545700601 : ℕ)^133*50000000000000^101 ≤ 35613155450251^101*2000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1545700601 2000000000 35613155450251 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3882867423/10000000000 : ℝ)^133 ≤ (14049249483/48828125000 : ℝ)^101 := by
    have hnat : (3882867423 : ℕ)^133*48828125000^101 ≤ 14049249483^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3882867423 10000000000 14049249483 48828125000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (345111/2500000000 : ℝ)^133 ≤ (826141523/100000000000000 : ℝ)^101 := by
    have hnat : (345111 : ℕ)^133*100000000000000^101 ≤ 826141523^101*2500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      345111 2500000000 826141523 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1545700601/2000000000 : ℝ), (3882867423/10000000000 : ℝ), (-345111/2500000000 : ℝ)] ![(35613155450251/50000000000000 : ℝ), (14049249483/48828125000 : ℝ), (826141523/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1545700601/2000000000 : ℝ)|^133 ≤ (35613155450251/50000000000000 : ℝ)^101
        have hw : |(1545700601/2000000000 : ℝ)|=(1545700601/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3882867423/10000000000 : ℝ)|^133 ≤ (14049249483/48828125000 : ℝ)^101
        have hw : |(3882867423/10000000000 : ℝ)|=(3882867423/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-345111/2500000000 : ℝ)|^133 ≤ (826141523/100000000000000 : ℝ)^101
        have hw : |(-345111/2500000000 : ℝ)|=(345111/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304062_s3_s3_21 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (-19069569/500000000 : ℝ)*x 0 + (803779087/1250000000 : ℝ)*x 1 + (-104874779/200000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (19069569/500000000 : ℝ)^133 ≤ (677445283393/50000000000000 : ℝ)^101 := by
    have hnat : (19069569 : ℕ)^133*50000000000000^101 ≤ 677445283393^101*500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      19069569 500000000 677445283393 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (803779087/1250000000 : ℝ)^133 ≤ (55907082409951/100000000000000 : ℝ)^101 := by
    have hnat : (803779087 : ℕ)^133*100000000000000^101 ≤ 55907082409951^101*1250000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      803779087 1250000000 55907082409951 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (104874779/200000000 : ℝ)^133 ≤ (21369013499859/50000000000000 : ℝ)^101 := by
    have hnat : (104874779 : ℕ)^133*50000000000000^101 ≤ 21369013499859^101*200000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      104874779 200000000 21369013499859 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-19069569/500000000 : ℝ), (803779087/1250000000 : ℝ), (-104874779/200000000 : ℝ)] ![(677445283393/50000000000000 : ℝ), (55907082409951/100000000000000 : ℝ), (21369013499859/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-19069569/500000000 : ℝ)|^133 ≤ (677445283393/50000000000000 : ℝ)^101
        have hw : |(-19069569/500000000 : ℝ)|=(19069569/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(803779087/1250000000 : ℝ)|^133 ≤ (55907082409951/100000000000000 : ℝ)^101
        have hw : |(803779087/1250000000 : ℝ)|=(803779087/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-104874779/200000000 : ℝ)|^133 ≤ (21369013499859/50000000000000 : ℝ)^101
        have hw : |(-104874779/200000000 : ℝ)|=(104874779/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304062_s3_s3_22 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (1654478523/2500000000 : ℝ)*x 0 + (-563370457/10000000000 : ℝ)*x 1 + (-2477646943/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1654478523/2500000000 : ℝ)^133 ≤ (14516432741841/25000000000000 : ℝ)^101 := by
    have hnat : (1654478523 : ℕ)^133*25000000000000^101 ≤ 14516432741841^101*2500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1654478523 2500000000 14516432741841 25000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (563370457/10000000000 : ℝ)^133 ≤ (1132337931011/50000000000000 : ℝ)^101 := by
    have hnat : (563370457 : ℕ)^133*50000000000000^101 ≤ 1132337931011^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      563370457 10000000000 1132337931011 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2477646943/5000000000 : ℝ)^133 ≤ (19834796579053/50000000000000 : ℝ)^101 := by
    have hnat : (2477646943 : ℕ)^133*50000000000000^101 ≤ 19834796579053^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2477646943 5000000000 19834796579053 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1654478523/2500000000 : ℝ), (-563370457/10000000000 : ℝ), (-2477646943/5000000000 : ℝ)] ![(14516432741841/25000000000000 : ℝ), (1132337931011/50000000000000 : ℝ), (19834796579053/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1654478523/2500000000 : ℝ)|^133 ≤ (14516432741841/25000000000000 : ℝ)^101
        have hw : |(1654478523/2500000000 : ℝ)|=(1654478523/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-563370457/10000000000 : ℝ)|^133 ≤ (1132337931011/50000000000000 : ℝ)^101
        have hw : |(-563370457/10000000000 : ℝ)|=(563370457/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2477646943/5000000000 : ℝ)|^133 ≤ (19834796579053/50000000000000 : ℝ)^101
        have hw : |(-2477646943/5000000000 : ℝ)|=(2477646943/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304062_s3_s3_23 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (1850278623/5000000000 : ℝ)*x 0 + (1389441581/2000000000 : ℝ)*x 1 + (1882796757/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1850278623/5000000000 : ℝ)^133 ≤ (27007256808001/100000000000000 : ℝ)^101 := by
    have hnat : (1850278623 : ℕ)^133*100000000000000^101 ≤ 27007256808001^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1850278623 5000000000 27007256808001 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1389441581/2000000000 : ℝ)^133 ≤ (61900019487847/100000000000000 : ℝ)^101 := by
    have hnat : (1389441581 : ℕ)^133*100000000000000^101 ≤ 61900019487847^101*2000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1389441581 2000000000 61900019487847 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1882796757/10000000000 : ℝ)^133 ≤ (2773180923339/25000000000000 : ℝ)^101 := by
    have hnat : (1882796757 : ℕ)^133*25000000000000^101 ≤ 2773180923339^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1882796757 10000000000 2773180923339 25000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1850278623/5000000000 : ℝ), (1389441581/2000000000 : ℝ), (1882796757/10000000000 : ℝ)] ![(27007256808001/100000000000000 : ℝ), (61900019487847/100000000000000 : ℝ), (2773180923339/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1850278623/5000000000 : ℝ)|^133 ≤ (27007256808001/100000000000000 : ℝ)^101
        have hw : |(1850278623/5000000000 : ℝ)|=(1850278623/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1389441581/2000000000 : ℝ)|^133 ≤ (61900019487847/100000000000000 : ℝ)^101
        have hw : |(1389441581/2000000000 : ℝ)|=(1389441581/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1882796757/10000000000 : ℝ)|^133 ≤ (2773180923339/25000000000000 : ℝ)^101
        have hw : |(1882796757/10000000000 : ℝ)|=(1882796757/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304062_s3_s3_27 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (4119732609/5000000000 : ℝ)*x 0 + (3197752759/10000000000 : ℝ)*x 1 + (-24483693/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4119732609/5000000000 : ℝ)^133 ≤ (77491340057519/100000000000000 : ℝ)^101 := by
    have hnat : (4119732609 : ℕ)^133*100000000000000^101 ≤ 77491340057519^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4119732609 5000000000 77491340057519 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3197752759/10000000000 : ℝ)^133 ≤ (22282507067749/100000000000000 : ℝ)^101 := by
    have hnat : (3197752759 : ℕ)^133*100000000000000^101 ≤ 22282507067749^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3197752759 10000000000 22282507067749 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (24483693/2500000000 : ℝ)^133 ≤ (45230571369/20000000000000 : ℝ)^101 := by
    have hnat : (24483693 : ℕ)^133*20000000000000^101 ≤ 45230571369^101*2500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      24483693 2500000000 45230571369 20000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4119732609/5000000000 : ℝ), (3197752759/10000000000 : ℝ), (-24483693/2500000000 : ℝ)] ![(77491340057519/100000000000000 : ℝ), (22282507067749/100000000000000 : ℝ), (45230571369/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4119732609/5000000000 : ℝ)|^133 ≤ (77491340057519/100000000000000 : ℝ)^101
        have hw : |(4119732609/5000000000 : ℝ)|=(4119732609/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3197752759/10000000000 : ℝ)|^133 ≤ (22282507067749/100000000000000 : ℝ)^101
        have hw : |(3197752759/10000000000 : ℝ)|=(3197752759/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-24483693/2500000000 : ℝ)|^133 ≤ (45230571369/20000000000000 : ℝ)^101
        have hw : |(-24483693/2500000000 : ℝ)|=(24483693/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c304062_s3 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, false]])
    (hprev2 : (0 : ℝ) ≤ ((85451/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(85451/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(4263/5000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(4263/5000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-6873/10000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-6873/10000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((2346/3125 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(2346/3125 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(75139/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(75139/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-28669/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-28669/50000 : ℝ)*X 1 2) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (76617/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (76617/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (76617/100000 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (76617/100000 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((1 : ℝ)*(X 0 2+X 2 2)) ∧ ((1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((1 : ℝ)*pair X 1 2) ∧ ((1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (76617/100000 : ℝ)*P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (76617/100000 : ℝ)*P 2 ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((1 : ℝ)*(X 0 1+X 1 1)) ∧ ((1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((1 : ℝ)*pair X 2 1) ∧ ((1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base7 : ((1 : ℝ)*T) ≤ (187821/100000 : ℝ) := by
    linarith only [f.Tcap]
  have base11 : ((1 : ℝ)*X 0 1+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    linarith only [(f.coord 0 1).2]
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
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
  rcases hprev2 with ⟨ratio_s2_0,ratio_s2_1,ratio_s2_2⟩
  have s3_pow0 : (85451/100000 : ℝ) ^ (33/8 : ℝ) ≤ (52279718631610234079/100000000000000000000 : ℝ) := by
    have hpowers : (85451/100000 : ℝ)^33 ≤ (52279718631610234079/100000000000000000000 : ℝ)^8 := by
      have hnat : (85451 : ℕ)^33*100000000000000000000^8 ≤ 52279718631610234079^8*100000^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        85451 100000 52279718631610234079 100000000000000000000 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (85451/100000 : ℝ)) (X := (52279718631610234079/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s3_corner0a : (152279718631610234079/100000000000000000000 : ℝ) ≤ (5536647429183299/5000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (152279718631610234079/100000000000000000000 : ℝ)^8 ≤ (5536647429183299/5000000000000000 : ℝ)^33 := by
      have hnat : (152279718631610234079 : ℕ)^8*5000000000000000^33 ≤ 5536647429183299^33*100000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        152279718631610234079 100000000000000000000 5536647429183299 5000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5536647429183299/5000000000000000 : ℝ)) (X := (152279718631610234079/100000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s3_corner0b : (102279718631610234079/50000000000000000000 : ℝ) ≤ (11894609445665957/10000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (102279718631610234079/50000000000000000000 : ℝ)^8 ≤ (11894609445665957/10000000000000000 : ℝ)^33 := by
      have hnat : (102279718631610234079 : ℕ)^8*10000000000000000^33 ≤ 11894609445665957^33*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        102279718631610234079 50000000000000000000 11894609445665957 10000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11894609445665957/10000000000000000 : ℝ)) (X := (102279718631610234079/50000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s3_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(536647429183299/4272550000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(821314587299359/8545100000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (85451/100000 : ℝ)) (alpha := (536647429183299/4272550000000000 : ℝ)) (beta := (821314587299359/8545100000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s3_pow0,s3_corner0a]) (by linarith only [s3_pow0,s3_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, false]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (85451/100000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s2_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(536647429183299/4272550000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(821314587299359/8545100000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s3_pow1 : (4263/5000 : ℝ) ^ (33/8 : ℝ) ≤ (6474921272813019313/12500000000000000000 : ℝ) := by
    have hpowers : (4263/5000 : ℝ)^33 ≤ (6474921272813019313/12500000000000000000 : ℝ)^8 := by
      have hnat : (4263 : ℕ)^33*12500000000000000000^8 ≤ 6474921272813019313^8*5000^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        4263 5000 6474921272813019313 12500000000000000000 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (4263/5000 : ℝ)) (X := (6474921272813019313/12500000000000000000 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s3_corner1a : (18974921272813019313/12500000000000000000 : ℝ) ≤ (11064816987405953/10000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (18974921272813019313/12500000000000000000 : ℝ)^8 ≤ (11064816987405953/10000000000000000 : ℝ)^33 := by
      have hnat : (18974921272813019313 : ℕ)^8*10000000000000000^33 ≤ 11064816987405953^33*12500000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        18974921272813019313 12500000000000000000 11064816987405953 10000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11064816987405953/10000000000000000 : ℝ)) (X := (18974921272813019313/12500000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s3_corner1b : (12724921272813019313/6250000000000000000 : ℝ) ≤ (11881042967154333/10000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (12724921272813019313/6250000000000000000 : ℝ)^8 ≤ (11881042967154333/10000000000000000 : ℝ)^33 := by
      have hnat : (12724921272813019313 : ℕ)^8*10000000000000000^33 ≤ 11881042967154333^33*6250000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12724921272813019313 6250000000000000000 11881042967154333 10000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11881042967154333/10000000000000000 : ℝ)) (X := (12724921272813019313/6250000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s3_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(1064816987405953/8526000000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(40811298987419/426300000000000 : ℝ)*((1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (4263/5000 : ℝ)) (alpha := (1064816987405953/8526000000000000 : ℝ)) (beta := (40811298987419/426300000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s3_pow1,s3_corner1a]) (by linarith only [s3_pow1,s3_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, false]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (4263/5000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s2_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(1064816987405953/8526000000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(40811298987419/426300000000000 : ℝ)*((1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s3_pow2 : (6873/10000 : ℝ) ^ (33/8 : ℝ) ≤ (10646299339413229009/50000000000000000000 : ℝ) := by
    have hpowers : (6873/10000 : ℝ)^33 ≤ (10646299339413229009/50000000000000000000 : ℝ)^8 := by
      have hnat : (6873 : ℕ)^33*50000000000000000000^8 ≤ 10646299339413229009^8*10000^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        6873 10000 10646299339413229009 50000000000000000000 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (6873/10000 : ℝ)) (X := (10646299339413229009/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s3_corner2a : (60646299339413229009/50000000000000000000 : ℝ) ≤ (10479087503839453/10000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (60646299339413229009/50000000000000000000 : ℝ)^8 ≤ (10479087503839453/10000000000000000 : ℝ)^33 := by
      have hnat : (60646299339413229009 : ℕ)^8*10000000000000000^33 ≤ 10479087503839453^33*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        60646299339413229009 50000000000000000000 10479087503839453 10000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10479087503839453/10000000000000000 : ℝ)) (X := (60646299339413229009/50000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s3_corner2b : (35646299339413229009/25000000000000000000 : ℝ) ≤ (10898114831033409/10000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (35646299339413229009/25000000000000000000 : ℝ)^8 ≤ (10898114831033409/10000000000000000 : ℝ)^33 := by
      have hnat : (35646299339413229009 : ℕ)^8*10000000000000000^33 ≤ 10898114831033409^33*25000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        35646299339413229009 25000000000000000000 10898114831033409 10000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10898114831033409/10000000000000000 : ℝ)) (X := (35646299339413229009/25000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s3_2 : P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2))+(159695834613151/2291000000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(104756831798489/1718250000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (6873/10000 : ℝ)) (alpha := (159695834613151/2291000000000000 : ℝ)) (beta := (104756831798489/1718250000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s3_pow2,s3_corner2a]) (by linarith only [s3_pow2,s3_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, false]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (6873/10000 : ℝ)*((-1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s2_2])
    change lpNorm p (pair X 2) ≤ ((-1 : ℝ)*pair X 2 2)+(159695834613151/2291000000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(104756831798489/1718250000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s3_0 : ((-679237391/5000000000 : ℝ)*X 0 0+(4992114713/10000000000 : ℝ)*X 0 1+(-6150304411/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304062_s3_s3_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_1 : ((2497978587/5000000000 : ℝ)*X 1 0+(-84821267/625000000 : ℝ)*X 1 1+(-6147534021/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304062_s3_s3_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_2 : ((84322981/156250000 : ℝ)*X 2 0+(2730729351/5000000000 : ℝ)*X 2 1+(904458667/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304062_s3_s3_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_7 : ((-1532596981/10000000000 : ℝ)*X 0 0+(2988082163/10000000000 : ℝ)*X 0 1+(-482698151/625000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304062_s3_s3_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_8 : ((420082371/1250000000 : ℝ)*X 1 0+(-520916817/5000000000 : ℝ)*X 1 1+(-7719911689/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304062_s3_s3_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_9 : ((3734018303/10000000000 : ℝ)*X 2 0+(7076958053/10000000000 : ℝ)*X 2 1+(819671511/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304062_s3_s3_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_13 : ((4141823303/10000000000 : ℝ)*X 0 0+(7517233877/10000000000 : ℝ)*X 0 1+(-165217/2000000000 : ℝ)*X 0 2+(4141823303/10000000000 : ℝ)*X 1 0+(7517233877/10000000000 : ℝ)*X 1 1+(-165217/2000000000 : ℝ)*X 1 2+(4141823303/10000000000 : ℝ)*X 2 0+(7517233877/10000000000 : ℝ)*X 2 1+(-165217/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304062_s3_s3_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_14 : ((-1027069531/10000000000 : ℝ)*X 0 0+(3322975499/10000000000 : ℝ)*X 0 1+(-7756596833/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304062_s3_s3_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_15 : ((1475872701/5000000000 : ℝ)*X 1 0+(-1527037819/10000000000 : ℝ)*X 1 1+(-7753323923/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304062_s3_s3_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_16 : ((6953933529/10000000000 : ℝ)*X 2 0+(3877491747/10000000000 : ℝ)*X 2 1+(411746699/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304062_s3_s3_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_20 : ((1545700601/2000000000 : ℝ)*X 0 0+(3882867423/10000000000 : ℝ)*X 0 1+(-345111/2500000000 : ℝ)*X 0 2+(1545700601/2000000000 : ℝ)*X 1 0+(3882867423/10000000000 : ℝ)*X 1 1+(-345111/2500000000 : ℝ)*X 1 2+(1545700601/2000000000 : ℝ)*X 2 0+(3882867423/10000000000 : ℝ)*X 2 1+(-345111/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304062_s3_s3_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_21 : ((-19069569/500000000 : ℝ)*X 0 0+(803779087/1250000000 : ℝ)*X 0 1+(-104874779/200000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304062_s3_s3_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_22 : ((1654478523/2500000000 : ℝ)*X 1 0+(-563370457/10000000000 : ℝ)*X 1 1+(-2477646943/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304062_s3_s3_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_23 : ((1850278623/5000000000 : ℝ)*X 2 0+(1389441581/2000000000 : ℝ)*X 2 1+(1882796757/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304062_s3_s3_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s3_27 : ((4119732609/5000000000 : ℝ)*X 0 0+(3197752759/10000000000 : ℝ)*X 0 1+(-24483693/2500000000 : ℝ)*X 0 2+(4119732609/5000000000 : ℝ)*X 1 0+(3197752759/10000000000 : ℝ)*X 1 1+(-24483693/2500000000 : ℝ)*X 1 2+(4119732609/5000000000 : ℝ)*X 2 0+(3197752759/10000000000 : ℝ)*X 2 1+(-24483693/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304062_s3_s3_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s3_0 : (0 : ℝ) ≤ ((2346/3125 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(2346/3125 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (38527375622858371741795831/2447103012500000000000000000000 : ℝ) := by norm_num
    linear_combination (674193399549/1000000000000 : ℝ)*(base7) + (269997/1000000000000 : ℝ)*(base39) + (14250743931/500000000000 : ℝ)*(base60) + (124195326763/50000000000 : ℝ)*(major_s3_0) + (124195326763/50000000000 : ℝ)*(major_s3_1) + (124195326763/50000000000 : ℝ)*(major_s3_2) + (2647531/250000000000 : ℝ)*(sp_s3_0) + (126677/15625000000 : ℝ)*(sp_s3_1) + (1453949909541/500000000000 : ℝ)*(sp_s3_7) + (2908023549667/1000000000000 : ℝ)*(sp_s3_8) + (363504072123/125000000000 : ℝ)*(sp_s3_9) + (577969095849/250000000000 : ℝ)*(sp_s3_13) + (61083889/500000000000 : ℝ)*(sp_s3_14) + (919989/1000000000000 : ℝ)*(sp_s3_22) + (818841491923/500000000000 : ℝ)*(f.failure) + (363504072123/125000000000 : ℝ)*(f.sum) + (9331455494480597/33677700000000000000000000000 : ℝ)*base62 + (28742076739981/42956250000000000000000000 : ℝ)*base65 + (1412535307447/5328750000000000000000000 : ℝ)*base66 + (4424723815893/114550000000000000000000000 : ℝ)*base69 + (9357534999520575673/29365236150000000000000000000000 : ℝ)*base71 + (134090592835551/854510000000000000000000000 : ℝ)*base72 + (162069333001939/426300000000000000000000000 : ℝ)*base75 + (7308343360197/26703437500000000000000000 : ℝ)*base77 + (5572607304328339/28459188515625000000000000000 : ℝ)*base79 + (6843/6250000000000000 : ℝ)*base86 + (6843/6250000000000000 : ℝ)*base88 + (6843/6250000000000000 : ℝ)*base90 + (1/1000000000000 : ℝ)*base93 + hcertificate_margin
  have ratio_s3_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(75139/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(75139/100000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (70413592492770104602270568529/4796321904500000000000000000000000 : ℝ) := by norm_num
    linear_combination (679741156833/1000000000000 : ℝ)*(base7) + (144091/1000000000000 : ℝ)*(base40) + (384607/1000000000000 : ℝ)*(base59) + (2431182466329/1000000000000 : ℝ)*(major_s3_0) + (2431182466329/1000000000000 : ℝ)*(major_s3_1) + (2431182466329/1000000000000 : ℝ)*(major_s3_2) + (62739/20000000000 : ℝ)*(sp_s3_0) + (367363/250000000000 : ℝ)*(sp_s3_2) + (3682061/31250000000 : ℝ)*(sp_s3_8) + (283387027219/100000000000 : ℝ)*(sp_s3_14) + (708438895797/250000000000 : ℝ)*(sp_s3_15) + (2833871939687/1000000000000 : ℝ)*(sp_s3_16) + (9130529559/4000000000 : ℝ)*(sp_s3_20) + (5970191/200000000000 : ℝ)*(sp_s3_27) + (1602921083871/1000000000000 : ℝ)*(f.failure) + (141693670457/50000000000 : ℝ)*(f.sum) + (111833574275265317/224518000000000000000000000000 : ℝ)*base62 + (153015630502249/286375000000000000000000000 : ℝ)*base64 + (1719548657417/142100000000000000000000000 : ℝ)*base67 + (1035156044920521/2291000000000000000000000000 : ℝ)*base68 + (36092186055296296293/48942060250000000000000000000000 : ℝ)*base70 + (2724554909844231/8545100000000000000000000000 : ℝ)*base73 + (216018362401979/2842000000000000000000000000 : ℝ)*base75 + (170671493748431/4272550000000000000000000000 : ℝ)*base77 + (2389916578314548699/6071293550000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base84 + (2211/12500000000000000 : ℝ)*base86 + (2211/12500000000000000 : ℝ)*base88 + (2211/12500000000000000 : ℝ)*base90 + (1/1000000000000 : ℝ)*base93 + hcertificate_margin
  have ratio_s3_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-28669/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-28669/50000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (1777390244254532687730541847/299770119031250000000000000000000 : ℝ) := by norm_num
    linear_combination (343852945731/1000000000000 : ℝ)*(base7) + (9841339/1000000000000 : ℝ)*(base11) + (84966944137/1000000000000 : ℝ)*(base39) + (595329465559/250000000000 : ℝ)*(major_s3_0) + (595329465559/250000000000 : ℝ)*(major_s3_1) + (595329465559/250000000000 : ℝ)*(major_s3_2) + (8187129/500000000000 : ℝ)*(sp_s3_0) + (4052981/1000000000000 : ℝ)*(sp_s3_2) + (139762037/1000000000000 : ℝ)*(sp_s3_9) + (1789281/1000000000000 : ℝ)*(sp_s3_20) + (595457407943/200000000000 : ℝ)*(sp_s3_21) + (186082078457/62500000000 : ℝ)*(sp_s3_22) + (1488584720147/500000000000 : ℝ)*(sp_s3_23) + (1913895635481/1000000000000 : ℝ)*(sp_s3_27) + (1570044479031/1000000000000 : ℝ)*(f.failure) + (186082078457/62500000000 : ℝ)*(f.sum) + (9392001865582271/168388500000000000000000000000 : ℝ)*base62 + (239534876296699/429562500000000000000000000 : ℝ)*base64 + (9074342822201/106575000000000000000000000 : ℝ)*base67 + (52344191823379/143187500000000000000000000 : ℝ)*base68 + (2311195284527845393/73413090375000000000000000000000 : ℝ)*base70 + (67850924292001/2136275000000000000000000000 : ℝ)*base73 + (758243443538573/2131500000000000000000000000 : ℝ)*base74 + (1526859564975361/4272550000000000000000000000 : ℝ)*base76 + (3139463075516482451/9106940325000000000000000000000 : ℝ)*base78 + (1271/12500000000000000 : ℝ)*base86 + (1271/12500000000000000 : ℝ)*base88 + (1271/12500000000000000 : ℝ)*base90 + hcertificate_margin
  exact ⟨ratio_s3_0,ratio_s3_1,ratio_s3_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, false]])
    (hprev2 : (0 : ℝ) ≤ ((85451/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(85451/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(4263/5000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(4263/5000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-6873/10000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-6873/10000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((2346/3125 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(2346/3125 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(75139/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(75139/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-28669/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-28669/50000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c304062_s3 p hpa hpb X hX hprev2

#print axioms solution

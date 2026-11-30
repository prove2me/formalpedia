-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c310057_s2
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T22:27:14.919981+00:00
-- url     : https://prove2.me/submissions/90b83116-e41f-4f57-81c9-83864b625448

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
theorem collision_support_c310057_s2_s2_1 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3323165889/10000000000 : ℝ)*x 0 + (-3321585703/10000000000 : ℝ)*x 1 + (6005508673/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3323165889/10000000000 : ℝ)^71 ≤ (4823887273639/20000000000000 : ℝ)^55 := by
    have hnat : (3323165889 : ℕ)^71*20000000000000^55 ≤ 4823887273639^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3323165889 10000000000 4823887273639 20000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3321585703/10000000000 : ℝ)^71 ≤ (6026158007819/25000000000000 : ℝ)^55 := by
    have hnat : (3321585703 : ℕ)^71*25000000000000^55 ≤ 6026158007819^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3321585703 10000000000 6026158007819 25000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6005508673/10000000000 : ℝ)^71 ≤ (12943982895363/25000000000000 : ℝ)^55 := by
    have hnat : (6005508673 : ℕ)^71*25000000000000^55 ≤ 12943982895363^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6005508673 10000000000 12943982895363 25000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3323165889/10000000000 : ℝ), (-3321585703/10000000000 : ℝ), (6005508673/10000000000 : ℝ)] ![(4823887273639/20000000000000 : ℝ), (6026158007819/25000000000000 : ℝ), (12943982895363/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3323165889/10000000000 : ℝ)|^71 ≤ (4823887273639/20000000000000 : ℝ)^55
        have hw : |(3323165889/10000000000 : ℝ)|=(3323165889/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-3321585703/10000000000 : ℝ)|^71 ≤ (6026158007819/25000000000000 : ℝ)^55
        have hw : |(-3321585703/10000000000 : ℝ)|=(3321585703/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(6005508673/10000000000 : ℝ)|^71 ≤ (12943982895363/25000000000000 : ℝ)^55
        have hw : |(6005508673/10000000000 : ℝ)|=(6005508673/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310057_s2_s2_2 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5691418139/10000000000 : ℝ)*x 0 + (2846875209/5000000000 : ℝ)*x 1 + (-180457631/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5691418139/10000000000 : ℝ)^71 ≤ (48307204953799/100000000000000 : ℝ)^55 := by
    have hnat : (5691418139 : ℕ)^71*100000000000000^55 ≤ 48307204953799^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5691418139 10000000000 48307204953799 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2846875209/5000000000 : ℝ)^71 ≤ (24166380493997/50000000000000 : ℝ)^55 := by
    have hnat : (2846875209 : ℕ)^71*50000000000000^55 ≤ 24166380493997^55*5000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2846875209 5000000000 24166380493997 50000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (180457631/2500000000 : ℝ)^71 ≤ (1680017021023/50000000000000 : ℝ)^55 := by
    have hnat : (180457631 : ℕ)^71*50000000000000^55 ≤ 1680017021023^55*2500000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      180457631 2500000000 1680017021023 50000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5691418139/10000000000 : ℝ), (2846875209/5000000000 : ℝ), (-180457631/2500000000 : ℝ)] ![(48307204953799/100000000000000 : ℝ), (24166380493997/50000000000000 : ℝ), (1680017021023/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5691418139/10000000000 : ℝ)|^71 ≤ (48307204953799/100000000000000 : ℝ)^55
        have hw : |(5691418139/10000000000 : ℝ)|=(5691418139/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2846875209/5000000000 : ℝ)|^71 ≤ (24166380493997/50000000000000 : ℝ)^55
        have hw : |(2846875209/5000000000 : ℝ)|=(2846875209/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-180457631/2500000000 : ℝ)|^71 ≤ (1680017021023/50000000000000 : ℝ)^55
        have hw : |(-180457631/2500000000 : ℝ)|=(180457631/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310057_s2_s2_6 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4557207509/10000000000 : ℝ)*x 0 + (2279537501/5000000000 : ℝ)*x 1 + (459350907/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4557207509/10000000000 : ℝ)^71 ≤ (36258612726029/100000000000000 : ℝ)^55 := by
    have hnat : (4557207509 : ℕ)^71*100000000000000^55 ≤ 36258612726029^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4557207509 10000000000 36258612726029 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2279537501/5000000000 : ℝ)^71 ≤ (7255558936529/20000000000000 : ℝ)^55 := by
    have hnat : (2279537501 : ℕ)^71*20000000000000^55 ≤ 7255558936529^55*5000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2279537501 5000000000 7255558936529 20000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (459350907/1250000000 : ℝ)^71 ≤ (5492718517227/20000000000000 : ℝ)^55 := by
    have hnat : (459350907 : ℕ)^71*20000000000000^55 ≤ 5492718517227^55*1250000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      459350907 1250000000 5492718517227 20000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4557207509/10000000000 : ℝ), (2279537501/5000000000 : ℝ), (459350907/1250000000 : ℝ)] ![(36258612726029/100000000000000 : ℝ), (7255558936529/20000000000000 : ℝ), (5492718517227/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4557207509/10000000000 : ℝ)|^71 ≤ (36258612726029/100000000000000 : ℝ)^55
        have hw : |(4557207509/10000000000 : ℝ)|=(4557207509/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2279537501/5000000000 : ℝ)|^71 ≤ (7255558936529/20000000000000 : ℝ)^55
        have hw : |(2279537501/5000000000 : ℝ)|=(2279537501/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(459350907/1250000000 : ℝ)|^71 ≤ (5492718517227/20000000000000 : ℝ)^55
        have hw : |(459350907/1250000000 : ℝ)|=(459350907/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310057_s2_s2_7 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-3090311709/10000000000 : ℝ)*x 0 + (2740230673/10000000000 : ℝ)*x 1 + (3332774541/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3090311709/10000000000 : ℝ)^71 ≤ (4392070596017/20000000000000 : ℝ)^55 := by
    have hnat : (3090311709 : ℕ)^71*20000000000000^55 ≤ 4392070596017^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3090311709 10000000000 4392070596017 20000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2740230673/10000000000 : ℝ)^71 ≤ (1175206821953/6250000000000 : ℝ)^55 := by
    have hnat : (2740230673 : ℕ)^71*6250000000000^55 ≤ 1175206821953^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2740230673 10000000000 1175206821953 6250000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3332774541/5000000000 : ℝ)^71 ≤ (5923633785573/10000000000000 : ℝ)^55 := by
    have hnat : (3332774541 : ℕ)^71*10000000000000^55 ≤ 5923633785573^55*5000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3332774541 5000000000 5923633785573 10000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-3090311709/10000000000 : ℝ), (2740230673/10000000000 : ℝ), (3332774541/5000000000 : ℝ)] ![(4392070596017/20000000000000 : ℝ), (1175206821953/6250000000000 : ℝ), (5923633785573/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-3090311709/10000000000 : ℝ)|^71 ≤ (4392070596017/20000000000000 : ℝ)^55
        have hw : |(-3090311709/10000000000 : ℝ)|=(3090311709/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2740230673/10000000000 : ℝ)|^71 ≤ (1175206821953/6250000000000 : ℝ)^55
        have hw : |(2740230673/10000000000 : ℝ)|=(2740230673/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3332774541/5000000000 : ℝ)|^71 ≤ (5923633785573/10000000000000 : ℝ)^55
        have hw : |(3332774541/5000000000 : ℝ)|=(3332774541/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310057_s2_s2_8 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3088834749/10000000000 : ℝ)*x 0 + (-2738921029/10000000000 : ℝ)*x 1 + (333387053/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3088834749/10000000000 : ℝ)^71 ≤ (21946805103667/100000000000000 : ℝ)^55 := by
    have hnat : (3088834749 : ℕ)^71*100000000000000^55 ≤ 21946805103667^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3088834749 10000000000 21946805103667 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2738921029/10000000000 : ℝ)^71 ≤ (4697927235091/25000000000000 : ℝ)^55 := by
    have hnat : (2738921029 : ℕ)^71*25000000000000^55 ≤ 4697927235091^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2738921029 10000000000 4697927235091 25000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (333387053/500000000 : ℝ)^71 ≤ (59261485939159/100000000000000 : ℝ)^55 := by
    have hnat : (333387053 : ℕ)^71*100000000000000^55 ≤ 59261485939159^55*500000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      333387053 500000000 59261485939159 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3088834749/10000000000 : ℝ), (-2738921029/10000000000 : ℝ), (333387053/500000000 : ℝ)] ![(21946805103667/100000000000000 : ℝ), (4697927235091/25000000000000 : ℝ), (59261485939159/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3088834749/10000000000 : ℝ)|^71 ≤ (21946805103667/100000000000000 : ℝ)^55
        have hw : |(3088834749/10000000000 : ℝ)|=(3088834749/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2738921029/10000000000 : ℝ)|^71 ≤ (4697927235091/25000000000000 : ℝ)^55
        have hw : |(-2738921029/10000000000 : ℝ)|=(2738921029/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(333387053/500000000 : ℝ)|^71 ≤ (59261485939159/100000000000000 : ℝ)^55
        have hw : |(333387053/500000000 : ℝ)|=(333387053/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310057_s2_s2_9 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5198571539/10000000000 : ℝ)*x 0 + (1289059339/2000000000 : ℝ)*x 1 + (-111544991/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5198571539/10000000000 : ℝ)^71 ≤ (21488302497923/50000000000000 : ℝ)^55 := by
    have hnat : (5198571539 : ℕ)^71*50000000000000^55 ≤ 21488302497923^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5198571539 10000000000 21488302497923 50000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1289059339/2000000000 : ℝ)^71 ≤ (5672179206233/10000000000000 : ℝ)^55 := by
    have hnat : (1289059339 : ℕ)^71*10000000000000^55 ≤ 5672179206233^55*2000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1289059339 2000000000 5672179206233 10000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (111544991/10000000000 : ℝ)^71 ≤ (60320584919/20000000000000 : ℝ)^55 := by
    have hnat : (111544991 : ℕ)^71*20000000000000^55 ≤ 60320584919^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      111544991 10000000000 60320584919 20000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5198571539/10000000000 : ℝ), (1289059339/2000000000 : ℝ), (-111544991/10000000000 : ℝ)] ![(21488302497923/50000000000000 : ℝ), (5672179206233/10000000000000 : ℝ), (60320584919/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5198571539/10000000000 : ℝ)|^71 ≤ (21488302497923/50000000000000 : ℝ)^55
        have hw : |(5198571539/10000000000 : ℝ)|=(5198571539/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1289059339/2000000000 : ℝ)|^71 ≤ (5672179206233/10000000000000 : ℝ)^55
        have hw : |(1289059339/2000000000 : ℝ)|=(1289059339/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-111544991/10000000000 : ℝ)|^71 ≤ (60320584919/20000000000000 : ℝ)^55
        have hw : |(-111544991/10000000000 : ℝ)|=(111544991/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310057_s2_s2_12 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (459518199/1000000000 : ℝ)*x 0 + (712150229/1250000000 : ℝ)*x 1 + (1148917037/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (459518199/1000000000 : ℝ)^71 ≤ (18324558108873/50000000000000 : ℝ)^55 := by
    have hnat : (459518199 : ℕ)^71*50000000000000^55 ≤ 18324558108873^55*1000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      459518199 1000000000 18324558108873 50000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (712150229/1250000000 : ℝ)^71 ≤ (48370585573639/100000000000000 : ℝ)^55 := by
    have hnat : (712150229 : ℕ)^71*100000000000000^55 ≤ 48370585573639^55*1250000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      712150229 1250000000 48370585573639 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1148917037/5000000000 : ℝ)^71 ≤ (1872537275539/12500000000000 : ℝ)^55 := by
    have hnat : (1148917037 : ℕ)^71*12500000000000^55 ≤ 1872537275539^55*5000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1148917037 5000000000 1872537275539 12500000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(459518199/1000000000 : ℝ), (712150229/1250000000 : ℝ), (1148917037/5000000000 : ℝ)] ![(18324558108873/50000000000000 : ℝ), (48370585573639/100000000000000 : ℝ), (1872537275539/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(459518199/1000000000 : ℝ)|^71 ≤ (18324558108873/50000000000000 : ℝ)^55
        have hw : |(459518199/1000000000 : ℝ)|=(459518199/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(712150229/1250000000 : ℝ)|^71 ≤ (48370585573639/100000000000000 : ℝ)^55
        have hw : |(712150229/1250000000 : ℝ)|=(712150229/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1148917037/5000000000 : ℝ)|^71 ≤ (1872537275539/12500000000000 : ℝ)^55
        have hw : |(1148917037/5000000000 : ℝ)|=(1148917037/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310057_s2_s2_13 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-2741797727/10000000000 : ℝ)*x 0 + (772198577/2500000000 : ℝ)*x 1 + (333277613/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2741797727/10000000000 : ℝ)^71 ≤ (4704297874623/25000000000000 : ℝ)^55 := by
    have hnat : (2741797727 : ℕ)^71*25000000000000^55 ≤ 4704297874623^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2741797727 10000000000 4704297874623 25000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (772198577/2500000000 : ℝ)^71 ≤ (21946434172479/100000000000000 : ℝ)^55 := by
    have hnat : (772198577 : ℕ)^71*100000000000000^55 ≤ 21946434172479^55*2500000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      772198577 2500000000 21946434172479 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (333277613/500000000 : ℝ)^71 ≤ (29618187157243/50000000000000 : ℝ)^55 := by
    have hnat : (333277613 : ℕ)^71*50000000000000^55 ≤ 29618187157243^55*500000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      333277613 500000000 29618187157243 50000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2741797727/10000000000 : ℝ), (772198577/2500000000 : ℝ), (333277613/500000000 : ℝ)] ![(4704297874623/25000000000000 : ℝ), (21946434172479/100000000000000 : ℝ), (29618187157243/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2741797727/10000000000 : ℝ)|^71 ≤ (4704297874623/25000000000000 : ℝ)^55
        have hw : |(-2741797727/10000000000 : ℝ)|=(2741797727/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(772198577/2500000000 : ℝ)|^71 ≤ (21946434172479/100000000000000 : ℝ)^55
        have hw : |(772198577/2500000000 : ℝ)|=(772198577/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(333277613/500000000 : ℝ)|^71 ≤ (29618187157243/50000000000000 : ℝ)^55
        have hw : |(333277613/500000000 : ℝ)|=(333277613/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310057_s2_s2_14 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (21410057/78125000 : ℝ)*x 0 + (-3087318031/10000000000 : ℝ)*x 1 + (6667744299/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (21410057/78125000 : ℝ)^71 ≤ (18805582386153/100000000000000 : ℝ)^55 := by
    have hnat : (21410057 : ℕ)^71*100000000000000^55 ≤ 18805582386153^55*78125000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      21410057 78125000 18805582386153 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3087318031/10000000000 : ℝ)^71 ≤ (21932894495763/100000000000000 : ℝ)^55 := by
    have hnat : (3087318031 : ℕ)^71*100000000000000^55 ≤ 21932894495763^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3087318031 10000000000 21932894495763 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6667744299/10000000000 : ℝ)^71 ≤ (59261523101277/100000000000000 : ℝ)^55 := by
    have hnat : (6667744299 : ℕ)^71*100000000000000^55 ≤ 59261523101277^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6667744299 10000000000 59261523101277 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(21410057/78125000 : ℝ), (-3087318031/10000000000 : ℝ), (6667744299/10000000000 : ℝ)] ![(18805582386153/100000000000000 : ℝ), (21932894495763/100000000000000 : ℝ), (59261523101277/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(21410057/78125000 : ℝ)|^71 ≤ (18805582386153/100000000000000 : ℝ)^55
        have hw : |(21410057/78125000 : ℝ)|=(21410057/78125000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-3087318031/10000000000 : ℝ)|^71 ≤ (21932894495763/100000000000000 : ℝ)^55
        have hw : |(-3087318031/10000000000 : ℝ)|=(3087318031/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(6667744299/10000000000 : ℝ)|^71 ≤ (59261523101277/100000000000000 : ℝ)^55
        have hw : |(6667744299/10000000000 : ℝ)|=(6667744299/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310057_s2_s2_15 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (6443048169/10000000000 : ℝ)*x 0 + (2600482629/5000000000 : ℝ)*x 1 + (-111543857/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6443048169/10000000000 : ℝ)^71 ≤ (28348124335339/50000000000000 : ℝ)^55 := by
    have hnat : (6443048169 : ℕ)^71*50000000000000^55 ≤ 28348124335339^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6443048169 10000000000 28348124335339 50000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2600482629/5000000000 : ℝ)^71 ≤ (43002152353567/100000000000000 : ℝ)^55 := by
    have hnat : (2600482629 : ℕ)^71*100000000000000^55 ≤ 43002152353567^55*5000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2600482629 5000000000 43002152353567 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (111543857/10000000000 : ℝ)^71 ≤ (150799483217/50000000000000 : ℝ)^55 := by
    have hnat : (111543857 : ℕ)^71*50000000000000^55 ≤ 150799483217^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      111543857 10000000000 150799483217 50000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6443048169/10000000000 : ℝ), (2600482629/5000000000 : ℝ), (-111543857/10000000000 : ℝ)] ![(28348124335339/50000000000000 : ℝ), (43002152353567/100000000000000 : ℝ), (150799483217/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6443048169/10000000000 : ℝ)|^71 ≤ (28348124335339/50000000000000 : ℝ)^55
        have hw : |(6443048169/10000000000 : ℝ)|=(6443048169/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2600482629/5000000000 : ℝ)|^71 ≤ (43002152353567/100000000000000 : ℝ)^55
        have hw : |(2600482629/5000000000 : ℝ)|=(2600482629/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-111543857/10000000000 : ℝ)|^71 ≤ (150799483217/50000000000000 : ℝ)^55
        have hw : |(-111543857/10000000000 : ℝ)|=(111543857/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310057_s2_s2_18 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2847608603/5000000000 : ℝ)*x 0 + (4597300229/10000000000 : ℝ)*x 1 + (2297826989/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2847608603/5000000000 : ℝ)^71 ≤ (48348834932263/100000000000000 : ℝ)^55 := by
    have hnat : (2847608603 : ℕ)^71*100000000000000^55 ≤ 48348834932263^55*5000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2847608603 5000000000 48348834932263 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4597300229/10000000000 : ℝ)^71 ≤ (36670926461759/100000000000000 : ℝ)^55 := by
    have hnat : (4597300229 : ℕ)^71*100000000000000^55 ≤ 36670926461759^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4597300229 10000000000 36670926461759 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2297826989/10000000000 : ℝ)^71 ≤ (7490119289057/50000000000000 : ℝ)^55 := by
    have hnat : (2297826989 : ℕ)^71*50000000000000^55 ≤ 7490119289057^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2297826989 10000000000 7490119289057 50000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2847608603/5000000000 : ℝ), (4597300229/10000000000 : ℝ), (2297826989/10000000000 : ℝ)] ![(48348834932263/100000000000000 : ℝ), (36670926461759/100000000000000 : ℝ), (7490119289057/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2847608603/5000000000 : ℝ)|^71 ≤ (48348834932263/100000000000000 : ℝ)^55
        have hw : |(2847608603/5000000000 : ℝ)|=(2847608603/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4597300229/10000000000 : ℝ)|^71 ≤ (36670926461759/100000000000000 : ℝ)^55
        have hw : |(4597300229/10000000000 : ℝ)|=(4597300229/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2297826989/10000000000 : ℝ)|^71 ≤ (7490119289057/50000000000000 : ℝ)^55
        have hw : |(2297826989/10000000000 : ℝ)|=(2297826989/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310057_s2_s2_19 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-3821351857/10000000000 : ℝ)*x 0 + (2877239159/10000000000 : ℝ)*x 1 + (2971838289/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3821351857/10000000000 : ℝ)^71 ≤ (14442759105481/50000000000000 : ℝ)^55 := by
    have hnat : (3821351857 : ℕ)^71*50000000000000^55 ≤ 14442759105481^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3821351857 10000000000 14442759105481 50000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2877239159/10000000000 : ℝ)^71 ≤ (5006418609251/25000000000000 : ℝ)^55 := by
    have hnat : (2877239159 : ℕ)^71*25000000000000^55 ≤ 5006418609251^55*10000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2877239159 10000000000 5006418609251 25000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2971838289/5000000000 : ℝ)^71 ≤ (51088807338573/100000000000000 : ℝ)^55 := by
    have hnat : (2971838289 : ℕ)^71*100000000000000^55 ≤ 51088807338573^55*5000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2971838289 5000000000 51088807338573 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-3821351857/10000000000 : ℝ), (2877239159/10000000000 : ℝ), (2971838289/5000000000 : ℝ)] ![(14442759105481/50000000000000 : ℝ), (5006418609251/25000000000000 : ℝ), (51088807338573/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-3821351857/10000000000 : ℝ)|^71 ≤ (14442759105481/50000000000000 : ℝ)^55
        have hw : |(-3821351857/10000000000 : ℝ)|=(3821351857/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2877239159/10000000000 : ℝ)|^71 ≤ (5006418609251/25000000000000 : ℝ)^55
        have hw : |(2877239159/10000000000 : ℝ)|=(2877239159/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2971838289/5000000000 : ℝ)|^71 ≤ (51088807338573/100000000000000 : ℝ)^55
        have hw : |(2971838289/5000000000 : ℝ)|=(2971838289/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310057_s2_s2_20 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (575520139/2000000000 : ℝ)*x 0 + (-954631873/2500000000 : ℝ)*x 1 + (2972933611/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (575520139/2000000000 : ℝ)^71 ≤ (156475959479/781250000000 : ℝ)^55 := by
    have hnat : (575520139 : ℕ)^71*781250000000^55 ≤ 156475959479^55*2000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      575520139 2000000000 156475959479 781250000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (954631873/2500000000 : ℝ)^71 ≤ (14428980574401/50000000000000 : ℝ)^55 := by
    have hnat : (954631873 : ℕ)^71*50000000000000^55 ≤ 14428980574401^55*2500000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      954631873 2500000000 14428980574401 50000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2972933611/5000000000 : ℝ)^71 ≤ (51113116016533/100000000000000 : ℝ)^55 := by
    have hnat : (2972933611 : ℕ)^71*100000000000000^55 ≤ 51113116016533^55*5000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2972933611 5000000000 51113116016533 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(575520139/2000000000 : ℝ), (-954631873/2500000000 : ℝ), (2972933611/5000000000 : ℝ)] ![(156475959479/781250000000 : ℝ), (14428980574401/50000000000000 : ℝ), (51113116016533/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(575520139/2000000000 : ℝ)|^71 ≤ (156475959479/781250000000 : ℝ)^55
        have hw : |(575520139/2000000000 : ℝ)|=(575520139/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-954631873/2500000000 : ℝ)|^71 ≤ (14428980574401/50000000000000 : ℝ)^55
        have hw : |(-954631873/2500000000 : ℝ)|=(954631873/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2972933611/5000000000 : ℝ)|^71 ≤ (51113116016533/100000000000000 : ℝ)^55
        have hw : |(2972933611/5000000000 : ℝ)|=(2972933611/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310057_s2_s2_21 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1194451179/2000000000 : ℝ)*x 0 + (544470737/1000000000 : ℝ)*x 1 + (-328238479/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1194451179/2000000000 : ℝ)^71 ≤ (12851536209199/25000000000000 : ℝ)^55 := by
    have hnat : (1194451179 : ℕ)^71*25000000000000^55 ≤ 12851536209199^55*2000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1194451179 2000000000 12851536209199 25000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (544470737/1000000000 : ℝ)^71 ≤ (45621245489241/100000000000000 : ℝ)^55 := by
    have hnat : (544470737 : ℕ)^71*100000000000000^55 ≤ 45621245489241^55*1000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      544470737 1000000000 45621245489241 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (328238479/5000000000 : ℝ)^71 ≤ (1486304825487/50000000000000 : ℝ)^55 := by
    have hnat : (328238479 : ℕ)^71*50000000000000^55 ≤ 1486304825487^55*5000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      328238479 5000000000 1486304825487 50000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1194451179/2000000000 : ℝ), (544470737/1000000000 : ℝ), (-328238479/5000000000 : ℝ)] ![(12851536209199/25000000000000 : ℝ), (45621245489241/100000000000000 : ℝ), (1486304825487/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1194451179/2000000000 : ℝ)|^71 ≤ (12851536209199/25000000000000 : ℝ)^55
        have hw : |(1194451179/2000000000 : ℝ)|=(1194451179/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(544470737/1000000000 : ℝ)|^71 ≤ (45621245489241/100000000000000 : ℝ)^55
        have hw : |(544470737/1000000000 : ℝ)|=(544470737/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-328238479/5000000000 : ℝ)|^71 ≤ (1486304825487/50000000000000 : ℝ)^55
        have hw : |(-328238479/5000000000 : ℝ)|=(328238479/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c310057_s2_s2_25 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1006887317/2500000000 : ℝ)*x 0 + (651774959/1250000000 : ℝ)*x 1 + (1758112539/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1006887317/2500000000 : ℝ)^71 ≤ (15456589117093/50000000000000 : ℝ)^55 := by
    have hnat : (1006887317 : ℕ)^71*50000000000000^55 ≤ 15456589117093^55*2500000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1006887317 2500000000 15456589117093 50000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (651774959/1250000000 : ℝ)^71 ≤ (10785865127709/25000000000000 : ℝ)^55 := by
    have hnat : (651774959 : ℕ)^71*25000000000000^55 ≤ 10785865127709^55*1250000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      651774959 1250000000 10785865127709 25000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1758112539/5000000000 : ℝ)^71 ≤ (25943361240117/100000000000000 : ℝ)^55 := by
    have hnat : (1758112539 : ℕ)^71*100000000000000^55 ≤ 25943361240117^55*5000000000^71 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1758112539 5000000000 25943361240117 100000000000000 71 55 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (71/16 : ℝ)) 71 55 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1006887317/2500000000 : ℝ), (651774959/1250000000 : ℝ), (1758112539/5000000000 : ℝ)] ![(15456589117093/50000000000000 : ℝ), (10785865127709/25000000000000 : ℝ), (25943361240117/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1006887317/2500000000 : ℝ)|^71 ≤ (15456589117093/50000000000000 : ℝ)^55
        have hw : |(1006887317/2500000000 : ℝ)|=(1006887317/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(651774959/1250000000 : ℝ)|^71 ≤ (10785865127709/25000000000000 : ℝ)^55
        have hw : |(651774959/1250000000 : ℝ)|=(651774959/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1758112539/5000000000 : ℝ)|^71 ≤ (25943361240117/100000000000000 : ℝ)^55
        have hw : |(1758112539/5000000000 : ℝ)|=(1758112539/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c310057_s2 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (161793/100000 : ℝ) (18111/10000 : ℝ) (2431/3125 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![false, false, true]])
    (hprev1 : (0 : ℝ) ≤ ((2306/3125 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(2306/3125 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(73647/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(73647/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(12187/50000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(12187/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((21363/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(21363/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(5339/12500 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(5339/12500 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(3479/50000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(3479/50000 : ℝ)*X 1 2) := by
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
  have order1 : 0 ≤ ((1 : ℝ)*(X 0 2+X 2 2)) ∧ ((1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((1 : ℝ)*pair X 1 2) ∧ ((1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (2431/3125 : ℝ)*P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (2431/3125 : ℝ)*P 2 ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((-1 : ℝ)*(X 0 1+X 1 1)) ∧ ((-1 : ℝ)*(X 0 1+X 1 1)) ≤ ((-1 : ℝ)*(X 0 0+X 1 0)) ∧ ((-1 : ℝ)*(X 0 0+X 1 0)) ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((-1 : ℝ)*pair X 2 1) ∧ ((-1 : ℝ)*pair X 2 1) ≤ ((-1 : ℝ)*pair X 2 0) ∧ ((-1 : ℝ)*pair X 2 0) ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base21 : ((1 : ℝ)*X 2 0+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 0).2]
  have base23 : ((1 : ℝ)*X 2 1+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 1).2]
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base50 : ((-1 : ℝ)*X 0 0+(1 : ℝ)*X 0 2+(-1 : ℝ)*X 2 0+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.2.1]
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
  rcases hprev1 with ⟨ratio_s1_0,ratio_s1_1,ratio_s1_2⟩
  have s2_pow0 : (2306/3125 : ℝ) ^ (35/8 : ℝ) ≤ (6614250125967639843/25000000000000000000 : ℝ) := by
    have hpowers : (2306/3125 : ℝ)^35 ≤ (6614250125967639843/25000000000000000000 : ℝ)^8 := by
      have hnat : (2306 : ℕ)^35*25000000000000000000^8 ≤ 6614250125967639843^8*3125^35 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2306 3125 6614250125967639843 25000000000000000000 35 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2306/3125 : ℝ)) (X := (6614250125967639843/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 35 8 (by norm_num) hpowers
    exact h
  have s2_corner0a : (31614250125967639843/25000000000000000000 : ℝ) ≤ (659449048898393/625000000000000 : ℝ) ^ (35/8 : ℝ) := by
    have hpowers : (31614250125967639843/25000000000000000000 : ℝ)^8 ≤ (659449048898393/625000000000000 : ℝ)^35 := by
      have hnat : (31614250125967639843 : ℕ)^8*625000000000000^35 ≤ 659449048898393^35*25000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        31614250125967639843 25000000000000000000 659449048898393 625000000000000 8 35 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (659449048898393/625000000000000 : ℝ)) (X := (31614250125967639843/25000000000000000000 : ℝ)) (by norm_num) 35 8 (by norm_num) hpowers
    exact h
  have s2_corner0b : (19114250125967639843/12500000000000000000 : ℝ) ≤ (11019436125464363/10000000000000000 : ℝ) ^ (35/8 : ℝ) := by
    have hpowers : (19114250125967639843/12500000000000000000 : ℝ)^8 ≤ (11019436125464363/10000000000000000 : ℝ)^35 := by
      have hnat : (19114250125967639843 : ℕ)^8*10000000000000000^35 ≤ 11019436125464363^35*12500000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        19114250125967639843 12500000000000000000 11019436125464363 10000000000000000 8 35 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11019436125464363/10000000000000000 : ℝ)) (X := (19114250125967639843/12500000000000000000 : ℝ)) (by norm_num) 35 8 (by norm_num) hpowers
    exact h
  have major_s2_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(34449048898393/461200000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(18730053723603/295168000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (35/8 : ℝ)) (rho := (2306/3125 : ℝ)) (alpha := (34449048898393/461200000000000 : ℝ)) (beta := (18730053723603/295168000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s2_pow0,s2_corner0a]) (by linarith only [s2_pow0,s2_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![false, false, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (2306/3125 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s1_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(34449048898393/461200000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(18730053723603/295168000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s2_pow1 : (73647/100000 : ℝ) ^ (35/8 : ℝ) ≤ (5246061600298617969/20000000000000000000 : ℝ) := by
    have hpowers : (73647/100000 : ℝ)^35 ≤ (5246061600298617969/20000000000000000000 : ℝ)^8 := by
      have hnat : (73647 : ℕ)^35*20000000000000000000^8 ≤ 5246061600298617969^8*100000^35 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        73647 100000 5246061600298617969 20000000000000000000 35 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (73647/100000 : ℝ)) (X := (5246061600298617969/20000000000000000000 : ℝ)) (by norm_num) (by norm_num) 35 8 (by norm_num) hpowers
    exact h
  have s2_corner1a : (25246061600298617969/20000000000000000000 : ℝ) ≤ (2109371693831483/2000000000000000 : ℝ) ^ (35/8 : ℝ) := by
    have hpowers : (25246061600298617969/20000000000000000000 : ℝ)^8 ≤ (2109371693831483/2000000000000000 : ℝ)^35 := by
      have hnat : (25246061600298617969 : ℕ)^8*2000000000000000^35 ≤ 2109371693831483^35*20000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25246061600298617969 20000000000000000000 2109371693831483 2000000000000000 8 35 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2109371693831483/2000000000000000 : ℝ)) (X := (25246061600298617969/20000000000000000000 : ℝ)) (by norm_num) 35 8 (by norm_num) hpowers
    exact h
  have s2_corner1b : (15246061600298617969/10000000000000000000 : ℝ) ≤ (5505979811561059/5000000000000000 : ℝ) ^ (35/8 : ℝ) := by
    have hpowers : (15246061600298617969/10000000000000000000 : ℝ)^8 ≤ (5505979811561059/5000000000000000 : ℝ)^35 := by
      have hnat : (15246061600298617969 : ℕ)^8*5000000000000000^35 ≤ 5505979811561059^35*10000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        15246061600298617969 10000000000000000000 5505979811561059 5000000000000000 8 35 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5505979811561059/5000000000000000 : ℝ)) (X := (15246061600298617969/10000000000000000000 : ℝ)) (by norm_num) 35 8 (by norm_num) hpowers
    exact h
  have major_s2_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(36457231277161/490980000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(465101153964703/7364700000000000 : ℝ)*((1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (35/8 : ℝ)) (rho := (73647/100000 : ℝ)) (alpha := (36457231277161/490980000000000 : ℝ)) (beta := (465101153964703/7364700000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s2_pow1,s2_corner1a]) (by linarith only [s2_pow1,s2_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![false, false, true]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (73647/100000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s1_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(36457231277161/490980000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(465101153964703/7364700000000000 : ℝ)*((1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s2_pow2 : (12187/50000 : ℝ) ^ (35/8 : ℝ) ≤ (207876205006010877/100000000000000000000 : ℝ) := by
    have hpowers : (12187/50000 : ℝ)^35 ≤ (207876205006010877/100000000000000000000 : ℝ)^8 := by
      have hnat : (12187 : ℕ)^35*100000000000000000000^8 ≤ 207876205006010877^8*50000^35 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12187 50000 207876205006010877 100000000000000000000 35 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (12187/50000 : ℝ)) (X := (207876205006010877/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 35 8 (by norm_num) hpowers
    exact h
  have s2_corner2a : (100207876205006010877/100000000000000000000 : ℝ) ≤ (2000949530205491/2000000000000000 : ℝ) ^ (35/8 : ℝ) := by
    have hpowers : (100207876205006010877/100000000000000000000 : ℝ)^8 ≤ (2000949530205491/2000000000000000 : ℝ)^35 := by
      have hnat : (100207876205006010877 : ℕ)^8*2000000000000000^35 ≤ 2000949530205491^35*100000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100207876205006010877 100000000000000000000 2000949530205491 2000000000000000 8 35 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2000949530205491/2000000000000000 : ℝ)) (X := (100207876205006010877/100000000000000000000 : ℝ)) (by norm_num) 35 8 (by norm_num) hpowers
    exact h
  have s2_corner2b : (50207876205006010877/50000000000000000000 : ℝ) ≤ (1000948771050573/1000000000000000 : ℝ) ^ (35/8 : ℝ) := by
    have hpowers : (50207876205006010877/50000000000000000000 : ℝ)^8 ≤ (1000948771050573/1000000000000000 : ℝ)^35 := by
      have hnat : (50207876205006010877 : ℕ)^8*1000000000000000^35 ≤ 1000948771050573^35*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50207876205006010877 50000000000000000000 1000948771050573 1000000000000000 8 35 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1000948771050573/1000000000000000 : ℝ)) (X := (50207876205006010877/50000000000000000000 : ℝ)) (by norm_num) 35 8 (by norm_num) hpowers
    exact h
  have major_s2_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(135647172213/69640000000000 : ℝ)*((-1 : ℝ)*(X 0 0+X 1 0))+(189602379131/97496000000000 : ℝ)*((-1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (35/8 : ℝ)) (rho := (12187/50000 : ℝ)) (alpha := (135647172213/69640000000000 : ℝ)) (beta := (189602379131/97496000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s2_pow2,s2_corner2a]) (by linarith only [s2_pow2,s2_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![false, false, true]] hX 2 (by
        change ((-1 : ℝ)*pair X 2 0) ≤ (12187/50000 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s1_2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(135647172213/69640000000000 : ℝ)*((-1 : ℝ)*pair X 2 0)+(189602379131/97496000000000 : ℝ)*((-1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s2_1 : ((3323165889/10000000000 : ℝ)*X 1 0+(-3321585703/10000000000 : ℝ)*X 1 1+(6005508673/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c310057_s2_s2_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_2 : ((5691418139/10000000000 : ℝ)*X 2 0+(2846875209/5000000000 : ℝ)*X 2 1+(-180457631/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c310057_s2_s2_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_6 : ((4557207509/10000000000 : ℝ)*X 0 0+(2279537501/5000000000 : ℝ)*X 0 1+(459350907/1250000000 : ℝ)*X 0 2+(4557207509/10000000000 : ℝ)*X 1 0+(2279537501/5000000000 : ℝ)*X 1 1+(459350907/1250000000 : ℝ)*X 1 2+(4557207509/10000000000 : ℝ)*X 2 0+(2279537501/5000000000 : ℝ)*X 2 1+(459350907/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c310057_s2_s2_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_7 : ((-3090311709/10000000000 : ℝ)*X 0 0+(2740230673/10000000000 : ℝ)*X 0 1+(3332774541/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c310057_s2_s2_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_8 : ((3088834749/10000000000 : ℝ)*X 1 0+(-2738921029/10000000000 : ℝ)*X 1 1+(333387053/500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c310057_s2_s2_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_9 : ((5198571539/10000000000 : ℝ)*X 2 0+(1289059339/2000000000 : ℝ)*X 2 1+(-111544991/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c310057_s2_s2_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_12 : ((459518199/1000000000 : ℝ)*X 0 0+(712150229/1250000000 : ℝ)*X 0 1+(1148917037/5000000000 : ℝ)*X 0 2+(459518199/1000000000 : ℝ)*X 1 0+(712150229/1250000000 : ℝ)*X 1 1+(1148917037/5000000000 : ℝ)*X 1 2+(459518199/1000000000 : ℝ)*X 2 0+(712150229/1250000000 : ℝ)*X 2 1+(1148917037/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c310057_s2_s2_12 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_13 : ((-2741797727/10000000000 : ℝ)*X 0 0+(772198577/2500000000 : ℝ)*X 0 1+(333277613/500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c310057_s2_s2_13 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_14 : ((21410057/78125000 : ℝ)*X 1 0+(-3087318031/10000000000 : ℝ)*X 1 1+(6667744299/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c310057_s2_s2_14 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_15 : ((6443048169/10000000000 : ℝ)*X 2 0+(2600482629/5000000000 : ℝ)*X 2 1+(-111543857/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c310057_s2_s2_15 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_18 : ((2847608603/5000000000 : ℝ)*X 0 0+(4597300229/10000000000 : ℝ)*X 0 1+(2297826989/10000000000 : ℝ)*X 0 2+(2847608603/5000000000 : ℝ)*X 1 0+(4597300229/10000000000 : ℝ)*X 1 1+(2297826989/10000000000 : ℝ)*X 1 2+(2847608603/5000000000 : ℝ)*X 2 0+(4597300229/10000000000 : ℝ)*X 2 1+(2297826989/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c310057_s2_s2_18 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_19 : ((-3821351857/10000000000 : ℝ)*X 0 0+(2877239159/10000000000 : ℝ)*X 0 1+(2971838289/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c310057_s2_s2_19 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_20 : ((575520139/2000000000 : ℝ)*X 1 0+(-954631873/2500000000 : ℝ)*X 1 1+(2972933611/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c310057_s2_s2_20 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_21 : ((1194451179/2000000000 : ℝ)*X 2 0+(544470737/1000000000 : ℝ)*X 2 1+(-328238479/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c310057_s2_s2_21 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s2_25 : ((1006887317/2500000000 : ℝ)*X 0 0+(651774959/1250000000 : ℝ)*X 0 1+(1758112539/5000000000 : ℝ)*X 0 2+(1006887317/2500000000 : ℝ)*X 1 0+(651774959/1250000000 : ℝ)*X 1 1+(1758112539/5000000000 : ℝ)*X 1 2+(1006887317/2500000000 : ℝ)*X 2 0+(651774959/1250000000 : ℝ)*X 2 1+(1758112539/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c310057_s2_s2_25 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s2_0 : (0 : ℝ) ≤ ((21363/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(21363/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (1092843424263687364959/243740000000000000000000000 : ℝ) := by norm_num
    linear_combination (2478147/1000000000000 : ℝ)*(base23) + (160677/250000000000 : ℝ)*(base39) + (11212555833/3906250000 : ℝ)*(base59) + (320216148623/250000000000 : ℝ)*(base60) + (5947882315511/1000000000000 : ℝ)*(major_s2_0) + (5947882315511/1000000000000 : ℝ)*(major_s2_1) + (5947882315511/1000000000000 : ℝ)*(major_s2_2) + (990587/200000000000 : ℝ)*(sp_s2_2) + (8219480077887/1000000000000 : ℝ)*(sp_s2_7) + (8219533438329/1000000000000 : ℝ)*(sp_s2_8) + (8219526007247/1000000000000 : ℝ)*(sp_s2_9) + (114882030561/31250000000 : ℝ)*(sp_s2_12) + (26680221/500000000000 : ℝ)*(sp_s2_13) + (4720187/1000000000000 : ℝ)*(sp_s2_25) + (183811484907/50000000000 : ℝ)*(f.failure) + (8219533438329/1000000000000 : ℝ)*(f.sum) + (324856051765283371/1709592360000000000000000000000 : ℝ)*base63 + (4040781276867/19499200000000000000000000 : ℝ)*base65 + (3316087675263127/7364700000000000000000000000 : ℝ)*base66 + (30853019542231/69640000000000000000000000 : ℝ)*base68 + (4526630814861941971/5620644400000000000000000000000 : ℝ)*base71 + (704402105315351/1475840000000000000000000000 : ℝ)*base72 + (210381121753741/490980000000000000000000000 : ℝ)*base74 + (49012904850937/461200000000000000000000000 : ℝ)*base76 + (104892062793288861731/543455942400000000000000000000000 : ℝ)*base79 + (3251/5000000000000000 : ℝ)*base87 + (3251/5000000000000000 : ℝ)*base89 + (3251/5000000000000000 : ℝ)*base91 + (1/1000000000000 : ℝ)*base92 + hcertificate_margin
  have ratio_s2_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(5339/12500 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(5339/12500 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (22211855553173090539017449603/2252754275520000000000000000000000 : ℝ) := by norm_num
    linear_combination (2068463/200000000000 : ℝ)*(base21) + (2870188590171/1000000000000 : ℝ)*(base59) + (1589982026267/1000000000000 : ℝ)*(base60) + (594763352491/100000000000 : ℝ)*(major_s2_0) + (594763352491/100000000000 : ℝ)*(major_s2_1) + (594763352491/100000000000 : ℝ)*(major_s2_2) + (10455533/1000000000000 : ℝ)*(sp_s2_1) + (1279681/100000000000 : ℝ)*(sp_s2_6) + (122576831/1000000000000 : ℝ)*(sp_s2_8) + (4109593917991/500000000000 : ℝ)*(sp_s2_13) + (4109527401809/500000000000 : ℝ)*(sp_s2_14) + (8219167084637/1000000000000 : ℝ)*(sp_s2_15) + (3676063130399/1000000000000 : ℝ)*(sp_s2_18) + (1040903/100000000000 : ℝ)*(sp_s2_21) + (3676075927209/1000000000000 : ℝ)*(f.failure) + (4109593917991/500000000000 : ℝ)*(f.sum) + (3846204303416609/24422748000000000000000000000 : ℝ)*base63 + (23994651705971/34820000000000000000000000 : ℝ)*base65 + (528789840127/1643906250000000000000000 : ℝ)*base67 + (10800882767109/34820000000000000000000000 : ℝ)*base69 + (45049841997282413/80294920000000000000000000000 : ℝ)*base71 + (261581945537801/737920000000000000000000000 : ℝ)*base73 + (1289418120757/4383750000000000000000000 : ℝ)*base75 + (17279986267519/46120000000000000000000000 : ℝ)*base77 + (1434320760776392609/7763656320000000000000000000000 : ℝ)*base79 + (74263/100000000000000000 : ℝ)*base86 + (74263/100000000000000000 : ℝ)*base88 + (74263/100000000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s2_2 : (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(3479/50000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(3479/50000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (23913052882727865356070877/2830499700000000000000000000000 : ℝ) := by norm_num
    linear_combination (13823/6250000000 : ℝ)*(base40) + (253201/125000000000 : ℝ)*(base50) + (791466185681/1000000000000 : ℝ)*(base59) + (88915891927/31250000000 : ℝ)*(major_s2_0) + (88915891927/31250000000 : ℝ)*(major_s2_1) + (88915891927/31250000000 : ℝ)*(major_s2_2) + (5274049/1000000000000 : ℝ)*(sp_s2_1) + (83013/5000000000 : ℝ)*(sp_s2_9) + (60024717/1000000000000 : ℝ)*(sp_s2_12) + (35479327/1000000000000 : ℝ)*(sp_s2_15) + (3932003856579/1000000000000 : ℝ)*(sp_s2_19) + (3931998582531/1000000000000 : ℝ)*(sp_s2_20) + (3931951774653/1000000000000 : ℝ)*(sp_s2_21) + (1758550385909/1000000000000 : ℝ)*(sp_s2_25) + (879305205313/500000000000 : ℝ)*(f.failure) + (3932003856579/1000000000000 : ℝ)*(f.sum) + (127103735829963289/427398090000000000000000000000 : ℝ)*base63 + (65800861298191/121870000000000000000000000 : ℝ)*base64 + (851475353132137/1841175000000000000000000000 : ℝ)*base66 + (520563829011/1088125000000000000000000 : ℝ)*base68 + (94640351705715313/702580550000000000000000000000 : ℝ)*base71 + (40829378808323/46120000000000000000000000 : ℝ)*base72 + (16768165186127/61372500000000000000000000 : ℝ)*base74 + (6344179897069/14412500000000000000000000 : ℝ)*base76 + (10362440984843192513/16982998200000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base83 + (1/1000000000000 : ℝ)*base85 + (6209/50000000000000000 : ℝ)*base87 + (6209/50000000000000000 : ℝ)*base89 + (6209/50000000000000000 : ℝ)*base91 + hcertificate_margin
  exact ⟨ratio_s2_0,ratio_s2_1,ratio_s2_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (161793/100000 : ℝ) (18111/10000 : ℝ) (2431/3125 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![false, false, true]])
    (hprev1 : (0 : ℝ) ≤ ((2306/3125 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(2306/3125 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(73647/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(73647/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(12187/50000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(12187/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((21363/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(21363/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(5339/12500 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(5339/12500 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(3479/50000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(3479/50000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c310057_s2 p hpa hpb X hX hprev1

#print axioms solution

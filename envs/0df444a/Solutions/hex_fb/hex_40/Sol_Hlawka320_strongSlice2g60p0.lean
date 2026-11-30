-- Prove2me | solution 1 for Hlawka320.strongSlice2g60p0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:40:16.723995+00:00
-- url     : https://prove2.me/submissions/3fe54c46-d4f2-404e-80d4-5a76ed0d3a67

import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 14000
set_option maxHeartbeats 30000000

section

open scoped BigOperators

namespace HlawkaSchatten.MatrixCertificate

noncomputable def quadratic {n : ℕ} (H : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, H i j * x i * x j

def scaledSchur {n : ℕ} (A : Fin (n+1) → Fin (n+1) → ℤ) (i j : Fin n) : ℤ :=
  A 0 0 * A i.succ j.succ - A 0 i.succ * A 0 j.succ

def check : (n : ℕ) → (Fin n → Fin n → ℤ) → Bool
  | 0, _ => true
  | n+1, A => decide (0 < A 0 0) && check n (scaledSchur A)

private theorem completeSquare {n : ℕ} (H : Fin (n+1) → Fin (n+1) → ℝ)
    (hH : ∀ i j, H i j = H j i) (x : Fin (n+1) → ℝ) :
    H 0 0 * quadratic H x =
      (H 0 0 * x 0 + ∑ i : Fin n, H 0 i.succ * x i.succ)^2 +
      quadratic (fun i j : Fin n => H 0 0 * H i.succ j.succ - H 0 i.succ * H 0 j.succ)
        (fun i : Fin n => x i.succ) := by
  let C := ∑ i : Fin n, H 0 i.succ*x i.succ
  let D := ∑ i : Fin n, ∑ j : Fin n, H i.succ j.succ*x i.succ*x j.succ
  have hr : (∑ j : Fin n, H 0 j.succ*x 0*x j.succ) = x 0*C := by
    simp only [C, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hc : (∑ i : Fin n, H i.succ 0*x i.succ*x 0) = x 0*C := by
    simp only [C, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hH i.succ 0]
    ring
  have hsplit : quadratic H x = H 0 0*x 0*x 0+x 0*C+x 0*C+D := by
    unfold quadratic
    rw [Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ,Finset.sum_add_distrib]
    rw [hr,hc]
    simp [D,add_assoc]
  have hd' : (∑ i : Fin n, ∑ j : Fin n, H 0 0*H i.succ j.succ*x i.succ*x j.succ) = H 0 0*D := by
    simp only [D,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hc' : (∑ i : Fin n, ∑ j : Fin n, H 0 i.succ*H 0 j.succ*x i.succ*x j.succ) = C*C := by
    simp only [C,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hS : quadratic (fun i j : Fin n => H 0 0*H i.succ j.succ-H 0 i.succ*H 0 j.succ)
      (fun i : Fin n => x i.succ) = H 0 0*D-C*C := by
    simp only [quadratic,sub_mul,Finset.sum_sub_distrib,hd',hc']
  rw [hsplit,hS]
  change H 0 0*(H 0 0*x 0*x 0+x 0*C+x 0*C+D) = (H 0 0*x 0+C)^2+(H 0 0*D-C*C)
  ring

theorem sound (n : ℕ) (A : Fin n → Fin n → ℤ) (hA : ∀ i j, A i j = A j i)
    (hcheck : check n A = true) (x : Fin n → ℝ) :
    0 ≤ quadratic (fun i j => (A i j : ℝ)) x := by
  induction n with
  | zero => simp [quadratic]
  | succ n ih =>
      have recorded : (decide (0 < A 0 0) && check n (scaledSchur A)) = true := hcheck
      have h := Bool.and_eq_true_iff.mp recorded
      have ha : (0:ℝ) < (A 0 0 : ℝ) := by exact_mod_cast of_decide_eq_true h.1
      have hS (i j : Fin n) : scaledSchur A i j = scaledSchur A j i := by
        unfold scaledSchur
        rw [hA i.succ j.succ,mul_comm (A 0 i.succ) (A 0 j.succ)]
      have hq := ih (scaledSchur A) hS h.2 (fun i : Fin n => x i.succ)
      simpa only [scaledSchur,Int.cast_sub,Int.cast_mul] using (show 0 ≤ quadratic _ x from by
        refine nonneg_of_mul_nonneg_left ?_ ha
        rw [mul_comm,completeSquare (fun i j => (A i j : ℝ)) (fun i j => by rw [hA i j]) x]
        exact add_nonneg (sq_nonneg _) (by simpa only [scaledSchur,Int.cast_sub,Int.cast_mul] using hq))


end HlawkaSchatten.MatrixCertificate
end

section

/- Portions adapted from the accepted Prove2Me proofs e2a20870, 936285f6, 5be64096 and 80c17568 (Apache-2.0). -/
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
namespace HlawkaSchatten.DiagonalCutoff12
theorem norm_cap_of_power_budget {p a U : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hU : 0 ≤ U) (b x : Fin 3 → ℝ)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    (hx : ∀ i, |x i| ≤ U*b i) (hbudget : (∑ i, (b i)^a) ≤ 1) :
    lpNorm p x ≤ U := by
  have hs : (∑ i, (b i)^p) ≤ 1 :=
    (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge'
      (hb0 i) (hb1 i) ha hap).trans hbudget
  have hsum : (∑ i, ‖x i‖^p) ≤ U^p := by
    calc
      _ ≤ ∑ i, U^p*(b i)^p := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs, ← Real.mul_rpow hU (hb0 i)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hx i) hp.le
      _ = U^p*(∑ i, (b i)^p) := by rw [Finset.mul_sum]
      _ ≤ U^p*1 := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hU p)
      _ = U^p := mul_one _
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg (x i)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [one_div, Real.rpow_rpow_inv hU hp.ne'] at h
  simpa only [lpNorm, one_div] using h
end HlawkaSchatten.DiagonalCutoff12
namespace HlawkaSchatten.DiagonalCutoff6
theorem norm_cap_power_sum {p a C : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hC : 0 < C) (x : Fin 3 → ℝ)
    (hx : ∀ i, |x i| ≤ C) (hbudget : (∑ i, |x i|^a) ≤ C^a) :
    lpNorm p x ≤ C := by
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget hp ha hap hC.le
    (fun i => |x i|/C) x
  · intro i; positivity
  · intro i; exact (div_le_one hC).mpr (hx i)
  · intro i; rw [mul_div_cancel₀ _ hC.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hC.le]
    rw [← Finset.sum_div]
    exact (div_le_one (Real.rpow_pos_of_pos hC a)).mpr hbudget
end HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalConstruction
theorem cyclicA_pos {p t : ℝ} (ht : 0 ≤ t) : 0 < cyclicA p t := by
  unfold cyclicA
  exact Real.rpow_pos_of_pos (by positivity) _

/-- The cyclic pair-sum norm is nonneg. -/
theorem cyclicB_nonneg (p t : ℝ) : 0 ≤ cyclicB p t := by
  unfold cyclicB
  positivity

/-- Raising `cyclicA` to the `p`-th power recovers `t^p + 2`. -/
theorem cyclicA_rpow {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    cyclicA p t ^ p = t ^ p + 2 := by
  rw [cyclicA, ← Real.rpow_mul (by positivity : 0 ≤ t ^ p + 2),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Raising `cyclicB` to the `p`-th power recovers `2|1-t|^p + 2^p`. -/
theorem cyclicB_rpow {p : ℝ} (hp : 0 < p) (t : ℝ) :
    cyclicB p t ^ p = 2 * |1 - t| ^ p + (2 : ℝ) ^ p := by
  rw [cyclicB, ← Real.rpow_mul (by positivity :
    0 ≤ 2 * |1 - t| ^ p + (2 : ℝ) ^ p), one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The denominator of the cyclic ratio is strictly positive for `p > 1`. -/
theorem cyclic_denominator_pos {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    0 < 6 * cyclicA p t - 3 * cyclicB p t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have habs : |1 - t| ^ p ≤ 1 + t ^ p := by
    rcases le_total t 1 with h | h
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ 1 by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith) hp0.le
      rw [Real.one_rpow] at hpow
      linarith [Real.rpow_nonneg ht p]
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ t by rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith) hp0.le
      linarith
  have htwo : (2 : ℝ) < (2 : ℝ) ^ p := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp
  have hlt : cyclicB p t ^ p < (2 * cyclicA p t) ^ p := by
    rw [cyclicB_rpow hp0, Real.mul_rpow (by norm_num) (cyclicA_pos ht).le,
      cyclicA_rpow hp0 ht]
    nlinarith [Real.rpow_nonneg ht p]
  have h := (Real.rpow_lt_rpow_iff (cyclicB_nonneg p t)
    (mul_nonneg (by norm_num) (cyclicA_pos ht).le) hp0).mp hlt
  linarith

/-- `cyclicA p` is continuous in `t`. -/
theorem continuous_cyclicA {p : ℝ} (hp : 0 < p) : Continuous (cyclicA p) := by
  exact ((Real.continuous_rpow_const hp.le).add continuous_const).rpow_const
    (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- `cyclicB p` is continuous in `t`. -/
theorem continuous_cyclicB {p : ℝ} (hp : 0 < p) : Continuous (cyclicB p) := by
  apply Continuous.rpow_const _ (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))
  exact (continuous_const.mul
    ((continuous_const.sub continuous_id).abs.rpow_const
      (fun _ ↦ Or.inr hp.le))).add continuous_const

/-- `cyclicRatio p` is continuous on `[0, ∞)`. -/
theorem continuousOn_cyclicRatio {p : ℝ} (hp : 1 < p) :
    ContinuousOn (cyclicRatio p) (Set.Ici 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  apply ContinuousOn.div
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_const.sub continuous_id).abs)).continuousOn
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_cyclicB hp0))).continuousOn
  · intro t ht
    exact (cyclic_denominator_pos hp ht).ne'

/-- The cyclic constant is attained at some `t ∈ [1/2, 2]`. -/
theorem cyclic_maximum_attained {p : ℝ} (hp : 1 < p) :
    ∃ t ∈ Set.Icc (1 / 2 : ℝ) 2, cyclicRatio p t = cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun t ht ↦ by
      simp only [Set.mem_Ici]; linarith [ht.1])
  obtain ⟨t, ht, heq⟩ := isCompact_Icc.exists_sSup_image_eq
    (Set.nonempty_Icc.mpr (by norm_num : (1 / 2 : ℝ) ≤ 2)) hc
  exact ⟨t, ht, heq.symm⟩

/-- Every cyclic ratio on `[1/2, 2]` is at most `cyclicConstant p`. -/
theorem cyclicRatio_le_constant {p t : ℝ} (hp : 1 < p)
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) 2) : cyclicRatio p t ≤ cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun s hs ↦ by
      simp only [Set.mem_Ici]; linarith [hs.1])
  exact le_csSup (isCompact_Icc.image_of_continuousOn hc).bddAbove
    (Set.mem_image_of_mem (cyclicRatio p) ht)

/-- At `t = 2`, the cyclic ratio equals 1. -/
theorem cyclicRatio_two (p : ℝ) : cyclicRatio p 2 = 1 := by
  have hA : 0 < cyclicA p 2 := cyclicA_pos (by norm_num)
  have hB : cyclicB p 2 = cyclicA p 2 := by
    norm_num [cyclicA, cyclicB, add_comm]
  rw [cyclicRatio, hB]
  norm_num only [sub_self, abs_zero, mul_zero, sub_zero]
  have hden : 6 * cyclicA p 2 - 3 * cyclicA p 2 = 3 * cyclicA p 2 := by ring
  rw [hden, div_self (by positivity)]

/-- The cyclic constant is at least 1. -/
theorem one_le_cyclicConstant {p : ℝ} (hp : 1 < p) : 1 ≤ cyclicConstant p := by
  rw [← cyclicRatio_two p]
  exact cyclicRatio_le_constant hp (by norm_num)


end HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4

theorem cyclicA_eq_norm {p t : ℝ} (ht : 0 ≤ t) :
    cyclicA p t = lpNorm p ![t,1,1] := by
  simp only [cyclicA,lpNorm,Fin.sum_univ_three]
  congr 1
  change t^p+2=‖t‖^p+‖(1:ℝ)‖^p+‖(1:ℝ)‖^p
  simp [Real.norm_eq_abs,abs_of_nonneg ht]
  ring

theorem cyclicB_eq_norm (p t : ℝ) :
    cyclicB p t = lpNorm p ![2,1-t,1-t] := by
  simp only [cyclicB,lpNorm,Fin.sum_univ_three]
  congr 1
  change 2*|1-t|^p+2^p=‖(2:ℝ)‖^p+‖1-t‖^p+‖1-t‖^p
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

/-- A witness bound retaining the small positive tails in the pair norm. -/
theorem cyclicConstant_lower_from_bounds {p k t AU CU BL : ℝ}
    (hp : 1 < p) (ht : t ∈ Set.Icc (1/2 : ℝ) 2) (hk : 1/2 ≤ k)
    (hA : cyclicA p t ≤ AU) (hC : (3 : ℝ)^(1/p) ≤ CU) (hB : BL ≤ cyclicB p t)
    (hmargin : (6*k-3)*AU+CU*(2-t) < 3*k*BL) :
    k < cyclicConstant p := by
  have hden := cyclic_denominator_pos hp (show 0 ≤ t by linarith [ht.1])
  have h1 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 6*k-3 by linarith)
  have h2 := mul_le_mul_of_nonneg_right hC (show 0 ≤ 2-t by linarith [ht.2])
  have h3 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 3*k by linarith)
  have hratio : k < cyclicRatio p t := by
    rw [cyclicRatio,abs_of_nonneg (show 0 ≤ 2-t by linarith [ht.2]),lt_div_iff₀ hden]
    nlinarith only [h1,h2,h3,hmargin]
  exact hratio.trans_le (cyclicRatio_le_constant hp ht)

/-- An affine supporting line for the singleton norm and a uniform pair cap
give a one-dimensional interval bound for the cyclic quotient. -/
theorem cyclicRatio_upper_from_affine {p t K alpha beta CL BU : ℝ}
    (hp : 1 < p) (ht : t ∈ Set.Icc (1/2 : ℝ) 2) (hK : 1/2 ≤ K)
    (hA : alpha*t+beta ≤ cyclicA p t) (hC : CL ≤ (3 : ℝ)^(1/p))
    (hB : cyclicB p t ≤ BU)
    (hmargin : 3*K*BU ≤ (6*K-3)*(alpha*t+beta)+CL*(2-t)) :
    cyclicRatio p t ≤ K := by
  have hden := cyclic_denominator_pos hp (show 0 ≤ t by linarith [ht.1])
  have h1 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 6*K-3 by linarith)
  have h2 := mul_le_mul_of_nonneg_right hC (show 0 ≤ 2-t by linarith [ht.2])
  have h3 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 3*K by linarith)
  rw [cyclicRatio,abs_of_nonneg (show 0 ≤ 2-t by linarith [ht.2]),div_le_iff₀ hden]
  nlinarith only [h1,h2,h3,hmargin]

theorem cyclicConstant_upper_of_ratios {p K : ℝ} (hp : 1 < p)
    (h : ∀ t ∈ Set.Icc (1/2 : ℝ) 2, cyclicRatio p t ≤ K) :
    cyclicConstant p ≤ K := by
  obtain ⟨t,ht,he⟩ := cyclic_maximum_attained hp
  rw [← he]
  exact h t ht

theorem cyclicA_cap_from_power {p a t C : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hap : a ≤ p)
    (ht : 0 ≤ t) (htC : t ≤ C) (hC : 1 ≤ C)
    (hbudget : t^a+2 ≤ C^a) : cyclicA p t ≤ C := by
  rw [cyclicA_eq_norm ht]
  apply norm_cap_power_sum hp ha hap (by linarith)
  · intro i; fin_cases i <;> simp [abs_of_nonneg ht] <;> linarith
  · simp [Fin.sum_univ_three,abs_of_nonneg ht]
    nlinarith only [hbudget]

theorem cyclicB_cap_from_power {p a t H C : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hap : a ≤ p)
    (hH : 0 ≤ H) (hHC : H ≤ C) (hC : 2 ≤ C) (ht : |1-t| ≤ H)
    (hbudget : (2 : ℝ)^a+2*H^a ≤ C^a) : cyclicB p t ≤ C := by
  rw [cyclicB_eq_norm]
  apply norm_cap_power_sum hp ha hap (by linarith)
  · intro i; fin_cases i <;> simp <;> linarith
  · have htail := Real.rpow_le_rpow (abs_nonneg (1-t)) ht ha
    simp [Fin.sum_univ_three]
    nlinarith only [htail,hbudget]

end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
def permutation3 : Fin 6 → Equiv.Perm (Fin 3) := ![
  Equiv.refl _, Equiv.swap 1 2, Equiv.swap 0 1,
  (Equiv.swap 1 2).trans (Equiv.swap 0 1),
  (Equiv.swap 0 1).trans (Equiv.swap 1 2), Equiv.swap 0 2]

end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
theorem lpNorm_antitone_exponent_three {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (X : Fin 3 → ℝ) : lpNorm q X ≤ lpNorm p X := by
  by_cases hX : X = 0
  · simp [hX,lpNorm_zero (show 0 < p by linarith),lpNorm_zero (show 0 < q by linarith)]
  have hp₀ : 0 < p := by linarith
  have hN := lpNorm_pos hp₀ hX
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget (a := p)
    (hp₀.trans_le hpq) hp₀.le hpq hN.le (fun i => |X i| / lpNorm p X) X
  · intro i; positivity
  · intro i; apply (div_le_one hN).mpr
    simpa only [Real.norm_eq_abs] using norm_apply_le_lpNorm hp X i
  · intro i; rw [mul_div_cancel₀ _ hN.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hN.le, ← Finset.sum_div]
    rw [lpNorm_rpow hp₀]
    simp only [Real.norm_eq_abs]
    have hm : (∑ i : Fin 3, |X i| ^ p) ≠ 0 := by
      rw [← show lpNorm p X ^ p = ∑ i : Fin 3, |X i| ^ p by simpa [Real.norm_eq_abs] using lpNorm_rpow hp₀ X]
      positivity
    rw [div_self hm]

end HlawkaSchatten.DiagonalCutoff4
end

section


/- Derivative facts adapted from the Prove2Me submissions 4753aff4-c621-4df6-9535-63c865f87fd0
   and de577b6b-0253-45ac-9b17-ccf002bb69a6. Authors Ezzeri Esa, bwdaugherty and Yuxuan Xu.
   Distributed under Apache-2.0. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace HlawkaSchatten.DiagonalConstruction

variable {ι : Type*} [Fintype ι]

/-- The power sum is nonneg. -/
theorem powerSum_nonneg (p : ℝ) (v : ι → ℝ) : 0 ≤ powerSum p v :=
  Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (v i)) p

/-- The power sum equals the `p`-norm raised to `p`. -/
theorem powerSum_eq_lpNorm_rpow {p : ℝ} (hp : 0 < p) (v : ι → ℝ) :
    powerSum p v = lpNorm p v ^ p := by
  rw [lpNorm_rpow hp]
  rfl

/-- The power sum is strictly positive for nonzero `v`. -/
theorem powerSum_pos {p : ℝ} (hp : 0 < p) {v : ι → ℝ} (hv : v ≠ 0) : 0 < powerSum p v := by
  rw [powerSum_eq_lpNorm_rpow hp]
  exact Real.rpow_pos_of_pos (lpNorm_pos hp hv) p

omit [Fintype ι] in
private theorem abs_rpow_mul_sq {q : ℝ} (hq : 0 < q) (x : ℝ) :
    |x| ^ q * x ^ 2 = |x| ^ (q + 2) := by
  by_cases hx : x = 0
  · simp [hx, hq.ne', show q + 2 ≠ 0 by linarith]
  · rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_add (abs_pos.mpr hx)]

/-- The quadratic form at `h = v` equals the power sum. -/
theorem powerQuad_self {p : ℝ} (hp : 2 < p) (v : ι → ℝ) :
    powerQuad p v v = powerSum p v := by
  unfold powerQuad powerSum
  apply Finset.sum_congr rfl
  intro i _
  simpa only [sub_add_cancel] using abs_rpow_mul_sq (by linarith : 0 < p - 2) (v i)

/-- The power residual decomposes into radial and tangential parts. -/
theorem powerResidual_eq {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (a : ℝ) :
    powerResidual p v h a = powerQuad p v h - 2 * a * powerPair p v h + a ^ 2 * powerSum p v := by
  rw [← powerQuad_self hp v]
  simp only [powerResidual, powerQuad, powerPair, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The optimal radial coefficient minimizes the residual. -/
theorem powerResidual_radial {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (hv : v ≠ 0) :
    powerResidual p v h (radialCoefficient p v h) =
      powerQuad p v h - powerPair p v h ^ 2 / powerSum p v := by
  rw [powerResidual_eq hp, radialCoefficient]
  field_simp [(powerSum_pos (by linarith : 0 < p) hv).ne']
  ring

/-- The residual at the optimal coefficient is minimal. -/
theorem powerResidual_min {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (hv : v ≠ 0) (a : ℝ) :
    powerResidual p v h (radialCoefficient p v h) ≤ powerResidual p v h a := by
  have hS := powerSum_pos (by linarith : 0 < p) hv
  rw [powerResidual_radial hp v h hv, powerResidual_eq hp]
  have hn := mul_nonneg hS.le (sq_nonneg (a - powerPair p v h / powerSum p v))
  have hmul : powerSum p v * (powerPair p v h / powerSum p v) = powerPair p v h :=
    mul_div_cancel₀ _ hS.ne'
  have hmul2 : powerSum p v * (powerPair p v h / powerSum p v) ^ 2 =
      powerPair p v h ^ 2 / powerSum p v := by field_simp
  nlinarith [congrArg (fun x : ℝ ↦ a * x) hmul]

/-- The power residual is nonneg. -/
theorem powerResidual_nonneg (p : ℝ) (v h : ι → ℝ) (a : ℝ) : 0 ≤ powerResidual p v h a :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (Real.rpow_nonneg (abs_nonneg (v i)) (p - 2)) (sq_nonneg (h i - a * v i))

/-- The norm Hessian is nonneg for `p ≥ 1`. -/
theorem normHessian_nonneg {p : ℝ} (hp : 1 ≤ p) (v h : ι → ℝ) : 0 ≤ normHessian p v h :=
  mul_nonneg (mul_nonneg (sub_nonneg.mpr hp) (Real.rpow_nonneg (powerSum_nonneg p v) _))
    (powerResidual_nonneg p v h _)

/-- The norm Hessian is bounded by the power residual. -/
theorem normHessian_le_residual {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (hv : v ≠ 0) (a : ℝ) :
    normHessian p v h ≤ (p - 1) * powerSum p v ^ (1 / p - 1) * powerResidual p v h a := by
  exact mul_le_mul_of_nonneg_left (powerResidual_min hp v h hv a)
    (mul_nonneg (by linarith) (Real.rpow_nonneg (powerSum_nonneg p v) _))

omit [Fintype ι] in
private theorem hasDerivAt_abs_power_slope {p : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ (p - 2) * x) ((p - 1) * |x| ^ (p - 2)) x := by
  have hq : 0 < p-2 := by linarith
  by_cases hx : x = 0
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have he : (fun t : ℝ ↦ t⁻¹ • (|0+t|^(p-2)*(0+t)-|0|^(p-2)*0)) =
        (fun t : ℝ ↦ |t|^(p-2)) := by
      funext t
      by_cases ht : t = 0
      · simp [ht,Real.zero_rpow hq.ne']
      · simp only [zero_add,mul_zero,sub_zero,smul_eq_mul]
        field_simp
    rw [he]
    have hc : ContinuousAt (fun t : ℝ ↦ |t|^(p-2)) 0 :=
      continuousAt_id.abs.rpow_const (Or.inr hq.le)
    simpa [Real.zero_rpow hq.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  · have h := ((hasDerivAt_abs hx).rpow_const (p := p-2)
      (Or.inl (abs_pos.mpr hx).ne')).mul (hasDerivAt_id x)
    have he : |x|^(p-2-1)*|x| = |x|^(p-2) := by
      rw [← Real.rpow_add_one (abs_pos.mpr hx).ne']
      congr 1
      ring
    have hsign : (SignType.sign x : ℝ)*x = |x| := by
      rcases lt_or_gt_of_ne hx with hn | hp
      · simp [hn, abs_of_neg hn]
      · simp [hp, abs_of_pos hp]
    have hd : ((SignType.sign x : ℝ)*(p-2)*|x|^(p-2-1))*x+|x|^(p-2)*1 =
        (p-1)*|x|^(p-2) := by
      calc
        _ = (p-2)*(|x|^(p-2-1)*((SignType.sign x : ℝ)*x))+|x|^(p-2) := by ring
        _ = (p-1)*|x|^(p-2) := by rw [hsign,he]; ring
    convert! h using 1
    simpa only [id_eq] using hd.symm


/-- Differentiability of the power sum along a line. -/
theorem hasDerivAt_powerSum_line {p : ℝ} (hp : 1 < p) (v h : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ powerSum p (v + s • h))
      (p * powerPair p (v + t • h) h) t := by
  have hi (i : ι) : HasDerivAt (fun s : ℝ ↦ |v i + s * h i| ^ p)
      (p * |v i + t * h i| ^ (p - 2) * (v i + t * h i) * h i) t := by
    simpa only [one_mul, id_eq, Function.comp_def] using
      (hasDerivAt_abs_rpow _ hp).comp t (((hasDerivAt_id t).mul_const (h i)).const_add (v i))
  simpa only [powerSum, powerPair, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    mul_assoc] using HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hi i)

/-- Differentiability of the first-order form along a line. -/
theorem hasDerivAt_powerPair_line {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ powerPair p (v + s • h) h)
      ((p - 1) * powerQuad p (v + t • h) h) t := by
  have hi (i : ι) := ((hasDerivAt_abs_power_slope hp (v i + t * h i)).comp t
    (((hasDerivAt_id t).mul_const (h i)).const_add (v i))).mul_const (h i)
  simpa only [powerPair, powerQuad, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    pow_two, mul_assoc, Function.comp_def, id_eq, one_mul] using
      HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hi i)

/-- Differentiability of the `p`-norm along a line. -/
theorem hasDerivAt_lpNorm_line {p : ℝ} (hp : 1 < p) (v h : ι → ℝ) (t : ℝ)
    (hv : v + t • h ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ lpNorm p (v + s • h)) (normSlope p (v + t • h) h) t := by
  have hp0 := zero_lt_one.trans hp
  have hh := (hasDerivAt_powerSum_line hp v h t).rpow_const (p := 1 / p)
    (Or.inl (powerSum_pos hp0 hv).ne')
  have he : p * powerPair p (v + t • h) h * (1 / p) * powerSum p (v + t • h) ^ (1 / p - 1) =
      normSlope p (v + t • h) h := by
    unfold normSlope
    field_simp
  convert hh using 1
  · rfl
  · exact he.symm

/-- Differentiability of the norm slope along a line. -/
theorem hasDerivAt_normSlope_line {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (t : ℝ)
    (hv : v + t • h ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ normSlope p (v + s • h) h) (normHessian p (v + t • h) h) t := by
  have hp0 : 0 < p := by linarith
  have hS := powerSum_pos hp0 hv
  have hh := ((hasDerivAt_powerSum_line (by linarith) v h t).rpow_const (p := 1 / p - 1)
    (Or.inl hS.ne')).mul (hasDerivAt_powerPair_line hp v h t)
  have hpow : powerSum p (v + t • h) ^ (1 / p - 1 - 1) =
      powerSum p (v + t • h) ^ (1 / p - 1) / powerSum p (v + t • h) := by
    rw [Real.rpow_sub hS, Real.rpow_one]
  have he : (p * powerPair p (v + t • h) h * (1 / p - 1) *
      powerSum p (v + t • h) ^ (1 / p - 1 - 1)) * powerPair p (v + t • h) h +
      powerSum p (v + t • h) ^ (1 / p - 1) * ((p - 1) * powerQuad p (v + t • h) h) =
        normHessian p (v + t • h) h := by
    rw [normHessian, powerResidual_radial (by linarith) _ _ hv, hpow]
    field_simp
    ring
  rwa [he] at hh

/-- The first-order form with a radial correction. -/
theorem powerPair_sub_smul {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (a : ℝ) :
    powerPair p v (h - a • v) = powerPair p v h - a * powerSum p v := by
  rw [← powerQuad_self hp v]
  simp only [powerPair, powerQuad, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The norm Hessian with a radial correction. -/
theorem normHessian_sub_smul {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (hv : v ≠ 0) (a : ℝ) :
    normHessian p v (h - a • v) = normHessian p v h := by
  simp only [normHessian, powerResidual_radial hp v _ hv, powerPair_sub_smul hp]
  congr 1
  have hquad : powerQuad p v (h - a • v) = powerResidual p v h a := rfl
  rw [hquad, powerResidual_eq hp]
  field_simp [(powerSum_pos (by linarith : 0 < p) hv).ne']
  ring

/-- The `(p-1)/p`-th power of the power sum root. -/
theorem powerSum_root_pred {p : ℝ} (hp : 0 < p) (v : ι → ℝ) :
    powerSum p v ^ (1 / p - 1) = (lpNorm p v ^ (p - 1))⁻¹ := by
  rw [powerSum_eq_lpNorm_rpow hp, ← Real.rpow_mul (lpNorm_nonneg p v),
    show p * (1 / p - 1) = -(p - 1) by field_simp; ring,
    Real.rpow_neg (lpNorm_nonneg p v)]

/-- The norm Hessian as a ratio of quadratic form to power sum. -/
theorem normHessian_eq_div {p : ℝ} (hp : 0 < p) (v h : ι → ℝ) :
    normHessian p v h = (p - 1) / lpNorm p v ^ (p - 1) *
      powerResidual p v h (radialCoefficient p v h) := by
  rw [normHessian, powerSum_root_pred hp]
  rfl

end HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalConstruction
theorem totalTriple_eq (X : Triple) : totalTriple X = X 0 + X 1 + X 2 := by
  simp [totalTriple, Fin.sum_univ_three]
/-- The deficit expressed in terms of power sums. -/
theorem tripleDeficit_eq_sums (p K : ℝ) (X : Triple) :
    tripleDeficit p K X = (2 * K - 1) * (∑ j, lpNorm p (X j)) +
      lpNorm p (totalTriple X) - K * (∑ j, lpNorm p (pairTriple X j)) := by
  simp only [tripleDeficit, hlawkaDeficit, totalTriple_eq, pairTriple, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- The total of a linearly perturbed triple. -/
theorem totalTriple_add_smul (X Z : Triple) (t : ℝ) :
    totalTriple (X + t • Z) = totalTriple X + t • totalTriple Z := by
  simp [totalTriple, Finset.sum_add_distrib, Finset.smul_sum]

/-- The pairs of a linearly perturbed triple. -/
theorem pairTriple_add_smul (X Z : Triple) (t : ℝ) :
    pairTriple (X + t • Z) = pairTriple X + t • pairTriple Z := by
  ext j i
  fin_cases j <;> simp [pairTriple] <;> ring

/-- Differentiability of the deficit along a line. -/
theorem hasDerivAt_tripleDeficit_line {p : ℝ} (hp : 1 < p) (K : ℝ) (X Z : Triple) (t : ℝ)
    (hcol0 : ∀ j, (X + t • Z) j ≠ 0)
    (htotal0 : totalTriple (X + t • Z) ≠ 0)
    (hpair0 : ∀ j, pairTriple (X + t • Z) j ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ tripleDeficit p K (X + s • Z))
      (deficitSlope p K (X + t • Z) Z) t := by
  have hcol (j : Fin 3) := hasDerivAt_lpNorm_line hp (X j) (Z j) t
    (hcol0 j)
  have htotal := hasDerivAt_lpNorm_line hp (totalTriple X) (totalTriple Z) t
    (by rw [← totalTriple_add_smul]; exact htotal0)
  have hpair (j : Fin 3) := hasDerivAt_lpNorm_line hp (pairTriple X j) (pairTriple Z j) t
    (by change (pairTriple X + t • pairTriple Z) j ≠ 0
        rw [← pairTriple_add_smul]; exact hpair0 j)
  have h := (((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ hcol j)).const_mul (2 * K - 1)).add
    htotal).sub ((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ hpair j)).const_mul K)
  convert! h using 1 <;>
    simp only [tripleDeficit_eq_sums, deficitSlope, totalTriple_add_smul, pairTriple_add_smul,
      Pi.add_apply, Pi.smul_apply]
  rfl

/-- Differentiability of the deficit slope along a line. -/
theorem hasDerivAt_deficitSlope_line {p : ℝ} (hp : 2 < p) (K : ℝ) (X Z : Triple) (t : ℝ)
    (hcol0 : ∀ j, (X + t • Z) j ≠ 0)
    (htotal0 : totalTriple (X + t • Z) ≠ 0)
    (hpair0 : ∀ j, pairTriple (X + t • Z) j ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ deficitSlope p K (X + s • Z) Z)
      (deficitHessian p K (X + t • Z) Z) t := by
  have hcol (j : Fin 3) := hasDerivAt_normSlope_line hp (X j) (Z j) t
    (hcol0 j)
  have htotal := hasDerivAt_normSlope_line hp (totalTriple X) (totalTriple Z) t
    (by rw [← totalTriple_add_smul]; exact htotal0)
  have hpair (j : Fin 3) := hasDerivAt_normSlope_line hp (pairTriple X j) (pairTriple Z j) t
    (by change (pairTriple X + t • pairTriple Z) j ≠ 0
        rw [← pairTriple_add_smul]; exact hpair0 j)
  have h := (((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ hcol j)).const_mul (2 * K - 1)).add
    htotal).sub ((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ hpair j)).const_mul K)
  convert! h using 1 <;>
    simp only [deficitSlope, deficitHessian, totalTriple_add_smul, pairTriple_add_smul,
      Pi.add_apply, Pi.smul_apply]
  rfl

/-- Continuity of the deficit functional. -/
theorem continuous_tripleDeficit {p : ℝ} (hp : 0 < p) (K : ℝ) :
    Continuous (tripleDeficit p K) := by
  have hc (j : Fin 3) : Continuous (fun X : Triple ↦ lpNorm p (X j)) :=
    (continuous_lpNorm hp).comp (continuous_apply j)
  have ht : Continuous (fun X : Triple ↦ lpNorm p (X 0 + X 1 + X 2)) :=
    (continuous_lpNorm hp).comp
      (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2))
  have hpairs (j k : Fin 3) : Continuous (fun X : Triple ↦ lpNorm p (X j + X k)) :=
    (continuous_lpNorm hp).comp ((continuous_apply j).add (continuous_apply k))
  exact ((continuous_const.mul (((hc 0).add (hc 1)).add (hc 2))).add ht).sub
    (continuous_const.mul (((hpairs 0 1).add (hpairs 0 2)).add (hpairs 1 2)))
end HlawkaSchatten.DiagonalRealBundle

open scoped BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.HessianCertificate

noncomputable def crossSquare (p : ℝ) (v z : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  |v i|^(p-2)*|v j|^(p-2)*(v i*z j-v j*z i)^2

noncomputable def crossSum (p : ℝ) (v z : Fin 3 → ℝ) : ℝ :=
  crossSquare p v z 0 1+crossSquare p v z 0 2+crossSquare p v z 1 2

theorem crossSum_eq {p : ℝ} (hp : 2 < p) (v z : Fin 3 → ℝ) :
    crossSum p v z = powerSum p v*powerQuad p v z-powerPair p v z^2 := by
  rw [← powerQuad_self hp v]
  simp only [crossSum,crossSquare,powerQuad,powerPair,Fin.sum_univ_three]
  ring

theorem normHessian_cross {p : ℝ} (hp : 2 < p) (v z : Fin 3 → ℝ) (hv : v ≠ 0) :
    normHessian p v z = (p-1)*(crossSum p v z / powerSum p v^(2-1/p)) := by
  have hs := powerSum_pos (by linarith only [hp] : 0 < p) hv
  have hres : powerResidual p v z (radialCoefficient p v z) = crossSum p v z/powerSum p v := by
    rw [powerResidual_radial hp v z hv,crossSum_eq hp]
    field_simp [hs.ne']
  rw [normHessian,hres]
  have hpow : powerSum p v^(1/p-1) / powerSum p v = 1 / powerSum p v^(2-1/p) := by
    calc
      _ = powerSum p v^(1/p-1-1) := by rw [Real.rpow_sub hs (1/p-1) 1,Real.rpow_one]
      _ = powerSum p v^(-(2-1/p)) := by congr 1; ring
      _ = _ := by simp only [Real.rpow_neg hs.le,one_div]
  calc
    _ = (p-1)*(crossSum p v z*(powerSum p v^(1/p-1)/powerSum p v)) := by ring
    _ = _ := by rw [hpow]; ring

theorem square_lower {e a b : ℝ} (he : 0 < e) :
    (1-e)*a^2 - (1/e-1)*b^2 ≤ (a+b)^2 := by
  refine le_of_sub_nonneg ?_
  apply nonneg_of_mul_nonneg_left _ he
  calc
    _ = (e*a+b)^2 := by field_simp [he.ne']; ring
    _ ≥ 0 := sq_nonneg _

theorem square_upper {e a b : ℝ} (he : 0 < e) :
    (a+b)^2 ≤ (1+e)*a^2+(1+1/e)*b^2 := by
  refine le_of_sub_nonneg ?_
  apply nonneg_of_mul_nonneg_left _ he
  calc
    _ = (e*a-b)^2 := by field_simp [he.ne']; ring
    _ ≥ 0 := sq_nonneg _

theorem square_center_error {x y u v rx ry : ℝ}
    (hx : |x| ≤ rx) (hy : |y| ≤ ry) :
    (x*u-y*v)^2 ≤ (rx+ry)*(rx*u^2+ry*v^2) := by
  have hrx : 0 ≤ rx := (abs_nonneg _).trans hx
  have hry : 0 ≤ ry := (abs_nonneg _).trans hy
  have habs : |x*u-y*v| ≤ rx*|u|+ry*|v| := by
    apply (abs_sub_le (x*u) 0 (y*v)).trans
    simp only [sub_zero,zero_sub,abs_neg,abs_mul]
    gcongr
  have hsq := (sq_le_sq₀ (abs_nonneg (x*u-y*v)) (by positivity)).mpr habs
  rw [sq_abs] at hsq
  apply hsq.trans
  apply le_of_sub_nonneg
  calc
    _ = rx*ry*(|u|-|v|)^2 := by
      rw [← sq_abs u,← sq_abs v]
      ring
    _ ≥ 0 := by positivity

end HlawkaSchatten.HessianCertificate
end

section

open scoped BigOperators
open HlawkaSchatten.MatrixCertificate HlawkaSchatten.HessianCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

theorem quadratic_rank_one {n : ℕ} (c : ℝ) (v x : Fin n → ℝ) :
    quadratic (fun i j => c*v i*v j) x=c*(∑ i,v i*x i)^2 := by
  simp only [pow_two,quadratic,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem quadratic_rounding_error {n : ℕ} (E : Fin n → Fin n → ℝ)
    (hE : ∀ i j, |E i j|≤1) (x : Fin n → ℝ) :
    -((n:ℝ)*(∑ i,(x i)^2))≤quadratic E x := by
  have point (i j : Fin n) : -(|x i| * |x j|)≤E i j*x i*x j := by
    have e : |E i j*x i*x j|≤|x i| * |x j| := by
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hE i j) (abs_nonneg (x i)))
        (abs_nonneg (x j))
    exact (neg_le_neg e).trans (neg_abs_le _)
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i∈Finset.univ) =>
    Finset.sum_le_sum (s:=Finset.univ) (fun j (_ : j∈Finset.univ) => point i j))
  have G := Finset.sum_mul_sq_le_sq_mul_sq (s:=Finset.univ)
    (fun _ : Fin n => (1:ℝ)) (fun i => |x i|)
  have G' : (∑ i,|x i|)^2≤(n:ℝ)*(∑ i,(x i)^2) := by
    simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,sq_abs] using G
  calc
    _ ≤ -((∑ i,|x i|)^2) := neg_le_neg G'
    _ = ∑ i,∑ j,-(|x i| * |x j|) := by
      simp only [pow_two,Finset.sum_mul,Finset.mul_sum,Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
    _ ≤ quadratic E x := H

theorem integer_padded_quadratic_nonneg {n : ℕ} {scale : ℝ} (hs : 0<scale)
    (M : Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℤ)
    (hA : ∀ i j,A i j=A j i) (hRound : ∀ i j,|scale*M i j-(A i j : ℝ)|≤1)
    (hCheck : check n (fun i j => A i j-(if i=j then (n:ℤ) else 0))=true)
    (x : Fin n → ℝ) : 0≤quadratic M x := by
  let B (i j : Fin n) := A i j-(if i=j then (n:ℤ) else 0)
  have hB (i j : Fin n) : B i j=B j i := by
    simp only [B,hA i j]
    by_cases h : i=j
    · subst j; rfl
    · simp only [if_neg h,if_neg (Ne.symm h)]
  have SPD := sound n B hB hCheck x
  have Error := quadratic_rounding_error (fun i j => scale*M i j-(A i j : ℝ)) hRound x
  have hDiag : (∑ i,∑ j, (if i=j then (n:ℝ) else 0)*x i*x j)=(n:ℝ)*(∑ i,(x i)^2) := by
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hSPD : 0≤quadratic (fun i j => (A i j : ℝ)) x-(n:ℝ)*(∑ i,(x i)^2) := by
    unfold quadratic at SPD ⊢
    simp only [B,Int.cast_sub,Int.cast_ite,Int.cast_natCast,Int.cast_zero,sub_mul,
      Finset.sum_sub_distrib,hDiag] at SPD
    exact SPD
  have hError : -((n:ℝ)*(∑ i,(x i)^2))≤scale*quadratic M x-quadratic (fun i j => (A i j : ℝ)) x := by
    unfold quadratic at Error ⊢
    simp only [sub_mul,Finset.sum_sub_distrib] at Error
    simp only [Finset.mul_sum,mul_assoc] at Error ⊢
    exact Error
  exact nonneg_of_mul_nonneg_right (by linarith only [hSPD,hError]) hs

private theorem split_cross_error {v₀ v₁ c₀ c₁ z₀ z₁ r₀ r₁ : ℝ}
    (h₀ : |v₀-c₀|≤r₀) (h₁ : |v₁-c₁|≤r₁) :
    ((v₀*z₁-v₁*z₀)-(c₀*z₁-c₁*z₀))^2≤(r₀+r₁)*(r₀*z₁^2+r₁*z₀^2) := by
  have H := square_center_error (u:=z₁) (v:=z₀) h₀ h₁
  rw [show (v₀*z₁-v₁*z₀)-(c₀*z₁-c₁*z₀)=(v₀-c₀)*z₁-(v₁-c₁)*z₀ by ring]
  exact H

theorem cross_square_interval_lower {v₀ v₁ c₀ c₁ z₀ z₁ r₀ r₁ ε gain bound : ℝ}
    (h₀ : |v₀-c₀|≤r₀) (h₁ : |v₁-c₁|≤r₁) (hε : 0<ε) (hε₁ : ε≤1)
    (hb : 0≤bound) (hg : bound≤gain) :
    bound*((1-ε)*(c₀*z₁-c₁*z₀)^2-(1/ε-1)*(r₀+r₁)*(r₀*z₁^2+r₁*z₀^2))≤
      gain*(v₀*z₁-v₁*z₀)^2 := by
  have E := split_cross_error (z₀:=z₀) (z₁:=z₁) h₀ h₁
  have hLoss : 0≤1/ε-1 := sub_nonneg.mpr ((le_div_iff₀ hε).mpr (by simpa using hε₁))
  have Q := square_lower (a:=c₀*z₁-c₁*z₀) (b:=(v₀*z₁-v₁*z₀)-(c₀*z₁-c₁*z₀)) hε
  rw [add_sub_cancel] at Q
  apply le_trans _ (mul_le_mul_of_nonneg_right hg (sq_nonneg _))
  apply mul_le_mul_of_nonneg_left _ hb
  linarith only [Q,mul_le_mul_of_nonneg_left E hLoss]

theorem cross_square_interval_upper {v₀ v₁ c₀ c₁ z₀ z₁ r₀ r₁ ε gain bound : ℝ}
    (h₀ : |v₀-c₀|≤r₀) (h₁ : |v₁-c₁|≤r₁) (hε : 0<ε)
    (hg : 0≤gain) (hb : gain≤bound) :
    gain*(v₀*z₁-v₁*z₀)^2≤
      bound*((1+ε)*(c₀*z₁-c₁*z₀)^2+(1+1/ε)*(r₀+r₁)*(r₀*z₁^2+r₁*z₀^2)) := by
  have E := split_cross_error (z₀:=z₀) (z₁:=z₁) h₀ h₁
  have hLoss : 0≤1+1/ε := by positivity
  have Q := square_upper (a:=c₀*z₁-c₁*z₀) (b:=(v₀*z₁-v₁*z₀)-(c₀*z₁-c₁*z₀)) hε
  rw [add_sub_cancel] at Q
  refine (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (hg.trans hb)
  linarith only [Q,mul_le_mul_of_nonneg_left E hLoss]


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def logScale : ℕ := 10^32

private theorem logScale_pos : 0<logScale := by decide

private theorem logScale_real_pos : 0<(logScale:ℝ) := by exact_mod_cast logScale_pos

def ceilDiv (a b : ℕ) : ℕ := (a+b-1)/b

private theorem le_ceilDiv_mul (a b : ℕ) (hb : 0<b) : a≤ceilDiv a b*b := by
  have h₁ := Nat.mod_lt (a+b-1) hb
  have h₂ := Nat.mod_add_div' (a+b-1) b
  unfold ceilDiv
  omega

private theorem floorDiv_real (a b : ℕ) (hb : 0<b) :
    ((a/b:ℕ):ℝ)≤(a:ℝ)/b := by
  rw [le_div_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem ceilDiv_real (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤(ceilDiv a b:ℝ) := by
  rw [div_le_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast le_ceilDiv_mul a b hb

private noncomputable abbrev logScaled (a : ℕ) : ℝ := (a:ℝ)/logScale

private theorem scaledFloor (a b : ℕ) (hb : 0<b) :
    logScaled (a*logScale/b)≤(a:ℝ)/b := by
  calc
    _ ≤ (((a*logScale:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*logScale) b hb) logScale_real_pos.le
    _ = _ := by push_cast; field_simp [logScale_real_pos.ne']

private theorem scaledCeil (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤logScaled (ceilDiv (a*logScale) b) := by
  calc
    _ = (((a*logScale:ℕ):ℝ)/b)/logScale := by
      push_cast
      field_simp [logScale_real_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*logScale) b hb) logScale_real_pos.le

private theorem scaledFloorMul (a b : ℕ) :
    logScaled (a*b/logScale)≤logScaled a*logScaled b := by
  calc
    _ ≤ (((a*b:ℕ):ℝ)/logScale)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem scaledCeilMul (a b : ℕ) :
    logScaled a*logScaled b≤logScaled (ceilDiv (a*b) logScale) := by
  calc
    _ = (((a*b:ℕ):ℝ)/logScale)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le

def lowerLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => lowerLogPower a b n*b/logScale

def upperLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => ceilDiv (upperLogPower a b n*b) logScale

private theorem lowerLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : logScaled a≤r) (hb : logScaled b≤r^2) (j : ℕ) :
    logScaled (lowerLogPower a b j)≤r^(2*j+1) := by
  induction j with
  | zero => simpa [lowerLogPower] using ha
  | succ j ih =>
    rw [lowerLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (scaledFloorMul _ _).trans (mul_le_mul ih hb (by positivity) (by positivity))

private theorem upperLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : r≤logScaled a) (hb : r^2≤logScaled b) (j : ℕ) :
    r^(2*j+1)≤logScaled (upperLogPower a b j) := by
  induction j with
  | zero => simpa [upperLogPower] using ha
  | succ j ih =>
    rw [upperLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (mul_le_mul ih hb (by positivity) (by positivity)).trans (scaledCeilMul _ _)

private theorem logTerm_floor (a b : ℕ) (hb : 0<b) :
    logScaled (2*a/b)≤2*logScaled a/b := by
  calc
    _ ≤ (((2*a:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (2*a) b hb) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem logTerm_ceil (m a b : ℕ) (hb : 0<b) :
    (m:ℝ)*logScaled a/b≤logScaled (ceilDiv (m*a) b) := by
  calc
    _ = (((m*a:ℕ):ℝ)/b)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (m*a) b hb) logScale_real_pos.le

def normalizedLogBoundsWithTerms (n a b : ℕ) : ℕ × ℕ :=
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let loSq := lo*lo/logScale
  let hiSq := ceilDiv (hi*hi) logScale
  (∑ j ∈ Finset.range n, 2*lowerLogPower lo loSq j/(2*j+1),
   (∑ j ∈ Finset.range n, ceilDiv (2*upperLogPower hi hiSq j) (2*j+1))+
           ceilDiv (9*upperLogPower hi hiSq n) 4)

theorem normalizedLogBoundsWithTerms_sound (n a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBoundsWithTerms n a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBoundsWithTerms n a b).2 := by
  let r := ((a-b:ℕ):ℝ)/((a+b:ℕ):ℝ)
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let ls := lo*lo/logScale
  let us := ceilDiv (hi*hi) logScale
  have hab_pos : 0<a+b := by omega
  have hr : 0≤r := by dsimp [r]; positivity
  have hA : (a:ℝ)≤2*(b:ℝ) := by exact_mod_cast hab
  have hB : (0:ℝ)<b := by exact_mod_cast hb
  have hA₀ : 0<(a:ℝ) := by exact_mod_cast (hb.trans_le hba)
  have hr₃ : r≤1/3 := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add,div_le_iff₀ (add_pos hA₀ hB)]
    linarith only [hA]
  have hr₁ : r<1 := hr₃.trans_lt (by norm_num)
  have hratio : (1+r)/(1-r)=(a:ℝ)/b := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add]
    field_simp [hB.ne']
    <;> ring
  have hlo : logScaled lo≤r := scaledFloor _ _ hab_pos
  have hhi : r≤logScaled hi := scaledCeil _ _ hab_pos
  have hls : logScaled ls≤r^2 := by
    rw [pow_two]
    exact (scaledFloorMul lo lo).trans (mul_le_mul hlo hlo (by positivity) hr)
  have hus : r^2≤logScaled us := by
    rw [pow_two]
    exact (mul_le_mul hhi hhi hr (by positivity)).trans (scaledCeilMul hi hi)
  have hLo (j : ℕ) : logScaled (2*lowerLogPower lo ls j/(2*j+1))≤
      2*(r^(2*j+1))/((2*j+1:ℕ):ℝ) := by
    exact (logTerm_floor _ _ (by omega)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (lowerLogPower_sound hr hlo hls j)
        (by norm_num)) (by positivity))
  have hHi (j : ℕ) : 2*(r^(2*j+1))/((2*j+1:ℕ):ℝ)≤
      logScaled (ceilDiv (2*upperLogPower hi us j) (2*j+1)) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus j) (by norm_num)) (by positivity)).trans ?_
    exact logTerm_ceil 2 _ _ (by omega)
  have hmainder : 2*(r^(2*n+1)/(1-r^2))≤logScaled (ceilDiv (9*upperLogPower hi us n) 4) := by
    have hrsq : r^2≤(1/3:ℝ)^2 := by gcongr
    have hn : 0<1-r^2 := by linarith only [hrsq]
    have hp : 0≤r^(2*n+1) := pow_nonneg hr _
    have hf : (2:ℝ)/(1-r^2)≤9/4 := by
      rw [div_le_iff₀ hn]
      linarith only [hrsq]
    have hrat : 2*(r^(2*n+1)/(1-r^2)) ≤ 9*r^(2*n+1)/4 := by
      calc
        _ = (2/(1-r^2))*r^(2*n+1) := by ring
        _ ≤ (9/4)*r^(2*n+1) := mul_le_mul_of_nonneg_right hf hp
        _ = _ := by ring
    refine hrat.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus n) (by norm_num)) (by norm_num)).trans ?_)
    exact logTerm_ceil 9 _ 4 (by decide)
  have C₁ := Real.sum_range_le_log_div hr hr₁ n
  have C₂ := Real.log_div_le_sum_range_add hr hr₁ n
  rw [hratio] at C₁ C₂
  have H₁ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hLo j
  have H₂ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hHi j
  simp only [logScaled,← Finset.sum_div,← Nat.cast_sum] at H₁ H₂
  push_cast at H₁ H₂
  have C (j : ℕ) : 2*r^(2*j+1)/(2*(j:ℝ)+1)=2*(r^(2*j+1)/(2*(j:ℝ)+1)) := by ring
  simp_rw [C,← Finset.mul_sum] at H₁ H₂
  constructor
  · change logScaled (∑ j ∈ Finset.range n,2*lowerLogPower lo ls j/(2*j+1))≤_
    simp only [logScaled,Nat.cast_sum]
    linarith only [H₁,C₁]
  · change _≤logScaled ((∑ j ∈ Finset.range n,ceilDiv (2*upperLogPower hi us j) (2*j+1))+
        ceilDiv (9*upperLogPower hi us n) 4)
    simp only [logScaled,Nat.cast_add,add_div,Nat.cast_sum] at hmainder ⊢
    linarith only [H₂,C₂,hmainder]

def normalizedLogBounds : ℕ → ℕ → ℕ × ℕ := normalizedLogBoundsWithTerms 22

theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 :=
  normalizedLogBoundsWithTerms_sound 22 a b hb hba hab


end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure LogWitness where
  num : ℕ
  den : ℕ
  shift : ℤ

def LogWitness.rational (a : LogWitness) : ℚ := (a.num:ℚ)/a.den*(2:ℚ)^a.shift

def LogWitness.Valid (a : LogWitness) (x : ℚ) : Prop :=
  0<a.den ∧ a.den≤a.num ∧ a.num≤2*a.den ∧ x=a.rational

instance (a : LogWitness) (x : ℚ) : Decidable (a.Valid x) := by
  unfold LogWitness.Valid
  infer_instance

private def logTwoIntegerBounds : ℕ × ℕ :=
  (69314718055994530941721528616600,69314718055994530941797688462369)

private theorem exact_log_two_bounds : normalizedLogBounds 2 1=logTwoIntegerBounds := by
  decide +kernel

def LogWitness.bounds (a : LogWitness) : ℤ × ℤ :=
  let l := normalizedLogBounds a.num a.den
  let base := logTwoIntegerBounds
  if 0≤a.shift then
    (l.1+a.shift*base.1,l.2+a.shift*base.2)
  else (l.1+a.shift*base.2,l.2+a.shift*base.1)

private theorem LogWitness.real_eq {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (x:ℝ)=(a.num:ℝ)/a.den*(2:ℝ)^a.shift := by
  rw [ha.2.2.2]
  simp [LogWitness.rational]

theorem LogWitness.real_pos {a : LogWitness} {x : ℚ} (ha : a.Valid x) : 0<(x:ℝ) := by
  rw [LogWitness.real_eq ha]
  have hn : 0<a.num := ha.1.trans_le ha.2.1
  have hn' : 0<(a.num:ℝ) := by exact_mod_cast hn
  have hd' : 0<(a.den:ℝ) := by exact_mod_cast ha.1
  exact mul_pos (div_pos hn' hd') (zpow_pos (by norm_num) _)

theorem LogWitness.sound {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (a.bounds.1:ℝ)/logScale≤Real.log (x:ℝ) ∧
      Real.log (x:ℝ)≤(a.bounds.2:ℝ)/logScale := by
  have hb := normalizedLogBounds_sound a.num a.den ha.1 ha.2.1 ha.2.2.1
  have ht := normalizedLogBounds_sound 2 1 (by decide) (by decide) (by decide)
  rw [exact_log_two_bounds] at ht
  norm_num at ht
  have hn : (0:ℝ)<a.num := by exact_mod_cast (ha.1.trans_le ha.2.1)
  have hd : (0:ℝ)<a.den := by exact_mod_cast ha.1
  rw [LogWitness.real_eq ha,Real.log_mul (div_pos hn hd).ne' (zpow_pos (by norm_num : (0:ℝ)<2) _).ne',
    Real.log_zpow]
  by_cases h : 0≤a.shift
  · rw [LogWitness.bounds,if_pos h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (0:ℝ)≤a.shift := by exact_mod_cast h
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonneg_left ht.1 hE),
      add_le_add hb.2 (mul_le_mul_of_nonneg_left ht.2 hE)⟩
  · rw [LogWitness.bounds,if_neg h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (a.shift:ℝ)≤0 := by exact_mod_cast (le_of_not_ge h)
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonpos_left ht.2 hE),
      add_le_add hb.2 (mul_le_mul_of_nonpos_left ht.1 hE)⟩

private theorem scale_pos : (0:ℝ)<logScale := by norm_num [logScale]

theorem rational_rpow_upper {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (p:ℚ)*(a.bounds.2:ℚ)≤(b.bounds.1:ℚ)) :
    (x:ℝ)^(p:ℝ)≤(y:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (p:ℝ)*(a.bounds.2:ℝ)≤(b.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _) (LogWitness.real_pos hb)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((mul_le_mul_of_nonneg_left (LogWitness.sound ha).2 hp').trans hs).trans (LogWitness.sound hb).1

theorem rational_rpow_lower {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (b.bounds.2:ℚ)≤(p:ℚ)*(a.bounds.1:ℚ)) :
    (y:ℝ)≤(x:ℝ)^(p:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (b.bounds.2:ℝ)≤(p:ℝ)*(a.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (LogWitness.real_pos hb) (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((LogWitness.sound hb).2.trans hs).trans (mul_le_mul_of_nonneg_left (LogWitness.sound ha).1 hp')


end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure RatInterval where
  lo : ℚ
  hi : ℚ

def RatInterval.Contains (I : RatInterval) (x : ℝ) : Prop := (I.lo:ℝ)≤x ∧ x≤(I.hi:ℝ)

def RatInterval.scale (b : ℚ) (I : RatInterval) : RatInterval :=
  if 0≤b then ⟨b*I.lo,b*I.hi⟩ else ⟨b*I.hi,b*I.lo⟩

def RatInterval.sum {ι : Type*} [Fintype ι] (F : ι → RatInterval) : RatInterval :=
  ⟨∑ i,(F i).lo,∑ i,(F i).hi⟩

def RatInterval.absUpper (I : RatInterval) : ℚ := max (-I.lo) I.hi

theorem RatInterval.contains_scale {x : ℝ} {I : RatInterval} (h : I.Contains x) (b : ℚ) :
    (I.scale b).Contains ((b:ℝ)*x) := by
  unfold RatInterval.Contains RatInterval.scale
  by_cases H : 0≤b
  · rw [if_pos H]
    have H' : (0:ℝ)≤b := by exact_mod_cast H
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left h.1 H',mul_le_mul_of_nonneg_left h.2 H'⟩
  · rw [if_neg H]
    have H' : (b:ℝ)≤0 := by exact_mod_cast (le_of_not_ge H)
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_left h.2 H',mul_le_mul_of_nonpos_left h.1 H'⟩

theorem RatInterval.contains_sum {ι : Type*} [Fintype ι] {F : ι → RatInterval} {f : ι → ℝ}
    (h : ∀ i,(F i).Contains (f i)) : (RatInterval.sum F).Contains (∑ i,f i) := by
  unfold RatInterval.sum RatInterval.Contains
  simp only [Rat.cast_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (h i).1,Finset.sum_le_sum fun i _ => (h i).2⟩

theorem RatInterval.abs_le_upper {x : ℝ} {I : RatInterval} (h : I.Contains x) :
    |x|≤(I.absUpper:ℝ) := by
  have h₁ : -I.lo≤I.absUpper := le_max_left _ _
  have h₂ : I.hi≤I.absUpper := le_max_right _ _
  have hL : -(I.lo:ℝ)≤(I.absUpper:ℝ) := by exact_mod_cast h₁
  have hR : (I.hi:ℝ)≤(I.absUpper:ℝ) := by exact_mod_cast h₂
  exact abs_le.mpr ⟨(neg_le_neg hL).trans_eq (neg_neg _)|>.trans h.1,h.2.trans hR⟩

end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure PowerIntervalCertificate where
  values : RatInterval
  argumentLog : LogWitness
  lowerLog : LogWitness
  upperLog : LogWitness

def lowerPowerExponent (x lo hi : ℚ) : ℚ := if x≤1 then hi else lo
def upperPowerExponent (x lo hi : ℚ) : ℚ := if x≤1 then lo else hi

def PowerIntervalCertificate.Valid (c : PowerIntervalCertificate) (x lo hi : ℚ) : Prop :=
  if x=0 then c.values.lo≤0 ∧ 0≤c.values.hi
  else c.argumentLog.Valid x ∧ c.upperLog.Valid c.values.hi ∧
    upperPowerExponent x lo hi*(c.argumentLog.bounds.2:ℚ)≤(c.upperLog.bounds.1:ℚ) ∧
    (c.values.lo≤0 ∨ c.lowerLog.Valid c.values.lo ∧
      (c.lowerLog.bounds.2:ℚ)≤lowerPowerExponent x lo hi*(c.argumentLog.bounds.1:ℚ))

instance (c : PowerIntervalCertificate) (x lo hi : ℚ) : Decidable (c.Valid x lo hi) := by
  unfold PowerIntervalCertificate.Valid
  split <;> infer_instance

theorem PowerIntervalCertificate.sound {c : PowerIntervalCertificate} {x lo hi : ℚ}
    (hc : c.Valid x lo hi) (hlo : 0<lo) {q : ℝ} (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) :
    c.values.Contains ((x:ℝ)^q) := by
  have hLo : (0:ℝ)<lo := by exact_mod_cast hlo
  have hq := hLo.trans_le hl
  have hHi : (0:ℝ)<hi := hq.trans_le hh
  by_cases hzero : x=0
  · rw [PowerIntervalCertificate.Valid,if_pos hzero] at hc
    rw [hzero,Rat.cast_zero,Real.zero_rpow hq.ne']
    exact ⟨by exact_mod_cast hc.1,by exact_mod_cast hc.2⟩
  rw [PowerIntervalCertificate.Valid,if_neg hzero] at hc
  obtain ⟨ha,hb,hhigh,hlow⟩ := hc
  have hpos := LogWitness.real_pos ha
  have hplo : 0≤lowerPowerExponent x lo hi := by
    unfold lowerPowerExponent
    split
    · exact_mod_cast hHi.le
    · exact hlo.le
  have hphi : 0≤upperPowerExponent x lo hi := by
    unfold upperPowerExponent
    split
    · exact hlo.le
    · exact_mod_cast hHi.le
  have hleft : (x:ℝ)^((lowerPowerExponent x lo hi):ℝ)≤(x:ℝ)^q := by
    unfold lowerPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hq.le hh
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hl
  have hright : (x:ℝ)^q≤(x:ℝ)^((upperPowerExponent x lo hi):ℝ) := by
    unfold upperPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hLo.le hl
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hh
  refine ⟨?_,hright.trans (rational_rpow_upper _ _ ha hb hphi hhigh)⟩
  rcases hlow with h | ⟨h,test⟩
  · exact (show (c.values.lo:ℝ)≤0 by exact_mod_cast h).trans (Real.rpow_nonneg hpos.le _)
  · exact (rational_rpow_lower _ _ ha h hplo test).trans hleft


end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def RatInterval.point (a : ℚ) : RatInterval := ⟨a,a⟩
def RatInterval.add (a b : RatInterval) : RatInterval := ⟨a.lo+b.lo,a.hi+b.hi⟩
def RatInterval.sub (a b : RatInterval) : RatInterval := ⟨a.lo-b.hi,a.hi-b.lo⟩
def RatInterval.mulNonneg (a b : RatInterval) : RatInterval := ⟨a.lo*b.lo,a.hi*b.hi⟩
def RatInterval.reciprocal (a : RatInterval) : RatInterval := ⟨1/a.hi,1/a.lo⟩

theorem RatInterval.point_contains (a : ℚ) : (RatInterval.point a).Contains (a:ℝ) :=
  ⟨le_rfl,le_rfl⟩

theorem RatInterval.contains_add {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.add b).Contains (x+y) := by
  simp only [RatInterval.add,RatInterval.Contains,Rat.cast_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem RatInterval.contains_sub {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.sub b).Contains (x-y) := by
  simp only [RatInterval.sub,RatInterval.Contains,Rat.cast_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩

def RatInterval.maximum (a b : RatInterval) : RatInterval :=
  ⟨max a.lo b.lo,max a.hi b.hi⟩

theorem RatInterval.contains_maximum {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.maximum b).Contains (max x y) := by
  simp only [RatInterval.maximum,RatInterval.Contains,Rat.cast_max]
  exact ⟨max_le_max ha.1 hb.1,max_le_max ha.2 hb.2⟩

def RatInterval.absolute (a : RatInterval) : RatInterval :=
  ⟨max 0 (max a.lo (-a.hi)),a.absUpper⟩

theorem RatInterval.contains_absolute {a : RatInterval} {x : ℝ} (ha : a.Contains x) :
    a.absolute.Contains |x| := by
  refine ⟨?_,RatInterval.abs_le_upper ha⟩
  simp only [RatInterval.absolute,Rat.cast_max,Rat.cast_zero,Rat.cast_neg]
  exact max_le (abs_nonneg _) (max_le (ha.1.trans (le_abs_self _))
    ((neg_le_neg ha.2).trans (neg_le_abs _)))

theorem RatInterval.contains_mulNonneg {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (h₁ : 0≤a.lo) (h₂ : 0≤b.lo) :
    (a.mulNonneg b).Contains (x*y) := by
  have h₁' : (0:ℝ)≤a.lo := by exact_mod_cast h₁
  have h₂' : (0:ℝ)≤b.lo := by exact_mod_cast h₂
  simp only [RatInterval.mulNonneg,RatInterval.Contains,Rat.cast_mul]
  exact ⟨mul_le_mul ha.1 hb.1 h₂' (h₁'.trans ha.1),
    mul_le_mul ha.2 hb.2 (h₂'.trans hb.1) (h₁'.trans (ha.1.trans ha.2))⟩

def RatInterval.mul (a b : RatInterval) : RatInterval :=
  let lower := b.scale a.lo
  let upper := b.scale a.hi
  ⟨min lower.lo upper.lo,max lower.hi upper.hi⟩

theorem RatInterval.contains_mul {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.mul b).Contains (x*y) := by
  have lo := RatInterval.contains_scale hb a.lo
  have hi := RatInterval.contains_scale hb a.hi
  simp only [RatInterval.mul,RatInterval.Contains,Rat.cast_min,Rat.cast_max] at ⊢
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (lo.1.trans (mul_le_mul_of_nonneg_right ha.1 hy)),
      (mul_le_mul_of_nonneg_right ha.2 hy).trans (hi.2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans (hi.1.trans (mul_le_mul_of_nonpos_right ha.2 hy)),
      (mul_le_mul_of_nonpos_right ha.1 hy).trans (lo.2.trans (le_max_left _ _))⟩

theorem RatInterval.contains_reciprocal {a : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : 0<a.lo) : a.reciprocal.Contains (1/x) := by
  have h₁' : (0:ℝ)<a.lo := by exact_mod_cast h₁
  simp only [RatInterval.reciprocal,RatInterval.Contains,Rat.cast_div,Rat.cast_one]
  exact ⟨one_div_le_one_div_of_le (h₁'.trans_le ha.1) ha.2,one_div_le_one_div_of_le h₁' ha.1⟩

def RatInterval.divPos (a b : RatInterval) : RatInterval :=
  a.mul b.reciprocal

theorem RatInterval.contains_divPos {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (hn : 0<b.lo) :
    (a.divPos b).Contains (x/y) := by
  simpa only [RatInterval.divPos,div_eq_mul_inv,one_mul] using
    RatInterval.contains_mul ha (RatInterval.contains_reciprocal hb hn)

theorem RatInterval.contains_divNonneg {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (h₁ : 0≤a.lo) (h₂ : 0<b.lo)
    (h₃ : 0≤b.reciprocal.lo) : (a.mulNonneg b.reciprocal).Contains (x/y) := by
  simpa only [div_eq_mul_inv,one_mul] using
    RatInterval.contains_mulNonneg ha (RatInterval.contains_reciprocal hb h₂) h₁ h₃

theorem RatInterval.contains_of_endpoints {a b : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : b.lo≤a.lo) (h₂ : a.hi≤b.hi) : b.Contains x := by
  exact ⟨(by exact_mod_cast h₁ : (b.lo:ℝ)≤a.lo).trans ha.1,
    ha.2.trans (by exact_mod_cast h₂)⟩

theorem RatInterval.contains_rpow_of_certificates {a exponent : RatInterval} {x q : ℝ}
    (ha : a.Contains x) (he : exponent.Contains q) (hX : 0≤a.lo) (hE : 0<exponent.lo)
    {left right : PowerIntervalCertificate}
    (hl : left.Valid a.lo exponent.lo exponent.hi) (hr : right.Valid a.hi exponent.lo exponent.hi) :
    (⟨left.values.lo,right.values.hi⟩ : RatInterval).Contains (x^q) := by
  have h0 : (0:ℝ)≤a.lo := by exact_mod_cast hX
  have h1 : (0:ℝ)<exponent.lo := by exact_mod_cast hE
  have hq : 0≤q := h1.le.trans he.1
  have hl' := PowerIntervalCertificate.sound hl hE he.1 he.2
  have hr' := PowerIntervalCertificate.sound hr hE he.1 he.2
  exact ⟨hl'.1.trans (Real.rpow_le_rpow h0 ha.1 hq),
    (Real.rpow_le_rpow (h0.trans ha.1) ha.2 hq).trans hr'.2⟩


end HlawkaSchatten.Threshold
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MatrixCertificate
  HlawkaSchatten.HessianCertificate HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

def crossFirst : Fin 3 → Fin 3 := ![0,0,1]
def crossSecond : Fin 3 → Fin 3 := ![1,2,2]

noncomputable def crossGain (p : ℝ) (v : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  |v (crossFirst i)|^(p-2)*|v (crossSecond i)|^(p-2)/powerSum p v^(2-1/p)

theorem normHessian_crossGain {p : ℝ} {v : Fin 3 → ℝ} (hp : 2<p) (hv : v≠0)
    (z : Fin 3 → ℝ) : normHessian p v z=(p-1)*∑ i,
      crossGain p v i*(v (crossFirst i)*z (crossSecond i)-v (crossSecond i)*z (crossFirst i))^2 := by
  rw [normHessian_cross hp v z hv]
  congr 1
  simp only [crossGain,crossSum,crossSquare,Fin.sum_univ_three,
    show crossFirst 0=0 from rfl,show crossFirst 1=0 from rfl,show crossFirst 2=1 from rfl,
    show crossSecond 0=1 from rfl,show crossSecond 1=2 from rfl,show crossSecond 2=2 from rfl]
  ring

theorem crossGain_in_interval {p : ℝ} {v : Fin 3 → ℝ} (i : Fin 3)
    {weights : Fin 3 → RatInterval} {D : RatInterval}
    (hw : ∀ j,(weights j).Contains (|v j|^(p-2)))
    (hD : D.Contains (powerSum p v^(2-1/p)))
    (hw₀ : ∀ j,0≤(weights j).lo) (hD₀ : 0<D.lo) (hD₁ : 0≤D.reciprocal.lo) :
    (((weights (crossFirst i)).mulNonneg (weights (crossSecond i))).mulNonneg D.reciprocal).Contains
      (crossGain p v i) := by
  unfold crossGain
  apply RatInterval.contains_divNonneg
  · exact RatInterval.contains_mulNonneg (hw _) (hw _) (hw₀ _) (hw₀ _)
  · exact hD
  · exact mul_nonneg (hw₀ _) (hw₀ _)
  · exact hD₀
  · exact hD₁

def rankOne {n : ℕ} (c : ℚ) (f : Fin n → ℚ) (i j : Fin n) : ℚ := c*f i*f j

def crossMatrix {n : ℕ} (negative : Bool) (c₀ c₁ r₀ r₁ ε gain : ℚ)
    (f₀ f₁ : Fin n → ℚ) (i j : Fin n) : ℚ :=
  let phi (k : Fin n) := c₀*f₁ k-c₁*f₀ k
  let nominal := if negative then -gain*(1+ε) else gain*(1-ε)
  let error := if negative then -gain*(1+1/ε)*(r₀+r₁) else -gain*(1/ε-1)*(r₀+r₁)
  rankOne nominal phi i j + rankOne (error*r₀) f₁ i j + rankOne (error*r₁) f₀ i j

theorem quadratic_add {n : ℕ} (A B : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    quadratic (fun i j => A i j+B i j) x=quadratic A x+quadratic B x := by
  simp only [quadratic,add_mul,Finset.sum_add_distrib]

theorem quadratic_rankOne {n : ℕ} (a : ℚ) (f : Fin n → ℚ) (x : Fin n → ℝ) :
    quadratic (fun i j => (rankOne a f i j : ℝ)) x=(a:ℝ)*(∑ i,(f i:ℝ)*x i)^2 := by
  simp only [rankOne,Rat.cast_mul]
  exact quadratic_rank_one (a:ℝ) _ x

theorem crossMatrix_eval {n : ℕ} (negative : Bool) (c₀ c₁ r₀ r₁ ε gain : ℚ)
    (f₀ f₁ : Fin n → ℚ) (x : Fin n → ℝ) :
    let z₀ := ∑ k,(f₀ k:ℝ)*x k
    let z₁ := ∑ k,(f₁ k:ℝ)*x k
    quadratic (fun i j => (crossMatrix negative c₀ c₁ r₀ r₁ ε gain f₀ f₁ i j:ℝ)) x =
      if negative then
        -(gain:ℝ)*((1+(ε:ℝ))*((c₀:ℝ)*z₁-(c₁:ℝ)*z₀)^2+
          (1+1/(ε:ℝ))*((r₀:ℝ)+(r₁:ℝ))*((r₀:ℝ)*z₁^2+(r₁:ℝ)*z₀^2))
      else
        (gain:ℝ)*((1-(ε:ℝ))*((c₀:ℝ)*z₁-(c₁:ℝ)*z₀)^2-
          (1/(ε:ℝ)-1)*((r₀:ℝ)+(r₁:ℝ))*((r₀:ℝ)*z₁^2+(r₁:ℝ)*z₀^2)) := by
  dsimp only
  have H : (∑ k, (↑(c₀*f₁ k-c₁*f₀ k):ℝ)*x k)=
      (c₀:ℝ)*(∑ k,(f₁ k:ℝ)*x k)-(c₁:ℝ)*(∑ k,(f₀ k:ℝ)*x k) := by
    simp only [Rat.cast_sub,Rat.cast_mul,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
  simp only [Rat.cast_sub,Rat.cast_mul] at H
  cases negative <;> simp only [crossMatrix,Rat.cast_add,quadratic_add,quadratic_rankOne,H,
    Bool.false_eq_true,if_false,if_true,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_sub,Rat.cast_neg] <;> ring

theorem crossMatrix_lower_bound {n : ℕ} {negative : Bool} {c₀ c₁ r₀ r₁ ε bound : ℚ}
    {v₀ v₁ gain : ℝ} (f₀ f₁ : Fin n → ℚ) (x : Fin n → ℝ)
    (h₀ : |v₀-c₀|≤r₀) (h₁ : |v₁-c₁|≤r₁) (hε : 0<ε) (hε₁ : ε≤1)
    (hgain : 0≤gain) (hbound : 0≤bound)
    (hg : if negative then gain≤bound else (bound:ℝ)≤gain) :
    quadratic (fun i j => (crossMatrix negative c₀ c₁ r₀ r₁ ε bound f₀ f₁ i j : ℝ)) x ≤
      (if negative then -gain else gain)*
        (v₀*(∑ k,(f₁ k:ℝ)*x k)-v₁*(∑ k,(f₀ k:ℝ)*x k))^2 := by
  have hε' : (0:ℝ)<ε := by exact_mod_cast hε
  have hε₁' : (ε:ℝ)≤1 := by exact_mod_cast hε₁
  have hb' : (0:ℝ)≤bound := by exact_mod_cast hbound
  rw [crossMatrix_eval]
  cases negative
  · exact cross_square_interval_lower h₀ h₁ hε' hε₁' hb' hg
  · simpa only [neg_mul,if_true] using neg_le_neg (cross_square_interval_upper h₀ h₁ hε' hgain hg
       (z₀:=∑ k,(f₀ k:ℝ)*x k) (z₁:=∑ k,(f₁ k:ℝ)*x k))


end HlawkaSchatten.MiddlePrimal
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def logWitnessFor (x : ℚ) : LogWitness :=
  if x.num≤0 then ⟨1,1,0⟩ else
    let a := x.num.natAbs
    let b := x.den
    let k := (a.log2:ℤ)-(b.log2:ℤ)
    let numerator := a <<< (-k).toNat
    let denominator := b <<< k.toNat
    if numerator<denominator then ⟨2*numerator,denominator,k-1⟩
    else ⟨numerator,denominator,k⟩

def packedPowerScale : ℕ := 10^13

def powerIntervalFromScaled (x : ℚ) (data : ℕ × ℕ) : PowerIntervalCertificate :=
  let lower := (data.1:ℚ)/packedPowerScale
  let upper := (data.2:ℚ)/packedPowerScale
  ⟨⟨lower,upper⟩,logWitnessFor x,logWitnessFor lower,logWitnessFor upper⟩


end HlawkaSchatten.Threshold
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

structure EndpointPowers where
  lower : ℕ × ℕ
  upper : ℕ × ℕ

def EndpointPowers.range (e : EndpointPowers) (a : RatInterval) : RatInterval :=
  ⟨(powerIntervalFromScaled a.lo e.lower).values.lo,(powerIntervalFromScaled a.hi e.upper).values.hi⟩

def EndpointPowers.Valid (e : EndpointPowers) (a ex : RatInterval) : Prop :=
  0≤a.lo ∧ 0<ex.lo ∧ (powerIntervalFromScaled a.lo e.lower).Valid a.lo ex.lo ex.hi ∧
    (powerIntervalFromScaled a.hi e.upper).Valid a.hi ex.lo ex.hi

instance endpointPowersValidDecidable (e : EndpointPowers) (a ex : RatInterval) : Decidable (e.Valid a ex) := by
  unfold EndpointPowers.Valid
  infer_instance

theorem EndpointPowers.sound {e : EndpointPowers} {a ex : RatInterval} {x q : ℝ}
    (h : e.Valid a ex) (hx : a.Contains x) (hq : ex.Contains q) :
    (e.range a).Contains (x^q) :=
  RatInterval.contains_rpow_of_certificates hx hq h.1 h.2.1 h.2.2.1 h.2.2.2

structure BlockPowers where
  momentPowers : Fin 3 → EndpointPowers
  weightPowers : Fin 3 → EndpointPowers
  denominatorPower : EndpointPowers

def BlockPowers.momentRange (b : BlockPowers) (x : Fin 3 → RatInterval) (j : Fin 3) : RatInterval :=
  (b.momentPowers j).range (x j).absolute

def BlockPowers.weightRange (b : BlockPowers) (x : Fin 3 → RatInterval) (j : Fin 3) : RatInterval :=
  (b.weightPowers j).range (x j).absolute

def BlockPowers.massRange (b : BlockPowers) (x : Fin 3 → RatInterval) : RatInterval :=
  ((b.momentRange x 0).add (b.momentRange x 1)).add (b.momentRange x 2)

def BlockPowers.denominatorRange (b : BlockPowers) (x : Fin 3 → RatInterval) : RatInterval :=
  b.denominatorPower.range (b.massRange x)

def weightExponent (p : RatInterval) : RatInterval := p.sub (RatInterval.point 2)
def denExponent (p : RatInterval) : RatInterval := (RatInterval.point 2).sub p.reciprocal

def BlockPowers.Valid (b : BlockPowers) (x : Fin 3 → RatInterval) (p : RatInterval) : Prop :=
  (∀ j, (b.momentPowers j).Valid (x j).absolute p ∧
    (b.weightPowers j).Valid (x j).absolute (weightExponent p)) ∧
  b.denominatorPower.Valid (b.massRange x) (denExponent p) ∧
  0 < (b.denominatorRange x).lo ∧ 0 ≤ (b.denominatorRange x).reciprocal.lo

instance blockPowersValidDecidable (b : BlockPowers) (x : Fin 3 → RatInterval) (p : RatInterval) : Decidable (b.Valid x p) := by
  unfold BlockPowers.Valid
  infer_instance

theorem BlockPowers.weight_contains {b : BlockPowers} {x : Fin 3 → RatInterval} {P : RatInterval}
    {p : ℝ} {v : Fin 3 → ℝ} (hb : b.Valid x P) (hx : ∀ j,(x j).Contains (v j))
    (hp : P.Contains p) (j : Fin 3) : (b.weightRange x j).Contains (|v j|^(p-2)) := by
  apply EndpointPowers.sound (hb.1 j).2 (RatInterval.contains_absolute (hx j))
  exact RatInterval.contains_sub hp (RatInterval.point_contains 2)

theorem BlockPowers.denominator_contains {b : BlockPowers} {x : Fin 3 → RatInterval} {P : RatInterval}
    {p : ℝ} {v : Fin 3 → ℝ} (hb : b.Valid x P) (hx : ∀ j,(x j).Contains (v j))
    (hp : P.Contains p) (hP : 0<P.lo) : (b.denominatorRange x).Contains (powerSum p v^(2-1/p)) := by
  have H (j : Fin 3) : (b.momentRange x j).Contains (|v j|^p) :=
    EndpointPowers.sound (hb.1 j).1 (RatInterval.contains_absolute (hx j)) hp
  have hm : (b.massRange x).Contains (powerSum p v) := by
    simp only [powerSum,Fin.sum_univ_three]
    exact RatInterval.contains_add (RatInterval.contains_add (H 0) (H 1)) (H 2)
  exact EndpointPowers.sound hb.2.1 hm
    (RatInterval.contains_sub (RatInterval.point_contains 2) (RatInterval.contains_reciprocal hp hP))

def BlockPowers.gainRange (b : BlockPowers) (x : Fin 3 → RatInterval) (j : Fin 3) : RatInterval :=
  ((b.weightRange x (crossFirst j)).mulNonneg (b.weightRange x (crossSecond j))).mulNonneg
    (b.denominatorRange x).reciprocal

theorem BlockPowers.gain_contains {b : BlockPowers} {x : Fin 3 → RatInterval} {P : RatInterval}
    {p : ℝ} {v : Fin 3 → ℝ} (hb : b.Valid x P) (hx : ∀ j,(x j).Contains (v j))
    (hp : P.Contains p) (hP : 0<P.lo) (j : Fin 3) :
    (b.gainRange x j).Contains (crossGain p v j) := by
  apply crossGain_in_interval j (b.weight_contains hb hx hp) (b.denominator_contains hb hx hp hP)
  · intro i
    change 0≤((powerIntervalFromScaled (x i).absolute.lo (b.weightPowers i).lower).values.lo)
    change 0≤((b.weightPowers i).lower.1:ℚ)/packedPowerScale
    positivity
  · exact hb.2.2.1
  · exact hb.2.2.2

theorem BlockPowers.gain_lo_nonneg {b : BlockPowers} {x : Fin 3 → RatInterval} {P : RatInterval}
    (hb : b.Valid x P) (j : Fin 3) : 0≤(b.gainRange x j).lo := by
  have h (i : Fin 3) : 0≤(b.weightRange x i).lo := by
    change 0≤((b.weightPowers i).lower.1:ℚ)/packedPowerScale
    positivity
  exact mul_nonneg (mul_nonneg (h _) (h _)) hb.2.2.2


end HlawkaSchatten.MiddlePrimal
end

section

/- The cyclic-vector norm identities and permutation average are adapted from
   Ezzeri Esa, bwdaugherty and Yuxuan Xu's Apache-2.0 Hlawka-Schatten proofs. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open Set
open scoped BigOperators

set_option autoImplicit false

namespace HlawkaSchatten.MiddlePrimal

/-- Permute both row and column indices of a triple. -/
def conjugate (e : Equiv.Perm (Fin 3)) (X : Triple) : Triple :=
  fun j i ↦ X (e j) (e i)

private def permutations : Fin 6 → Equiv.Perm (Fin 3) :=
  ![Equiv.refl _, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
    (Equiv.swap 0 1).trans (Equiv.swap 1 2), (Equiv.swap 1 2).trans (Equiv.swap 0 1)]

private theorem tripleDeficit_conjugate_six (p K : ℝ) (X : Triple) (k : Fin 6) :
    tripleDeficit p K (conjugate (permutations k) X) = tripleDeficit p K X := by
  have he (e : Equiv.Perm (Fin 3)) :
      tripleDeficit p K (conjugate e X) = hlawkaDeficit p K (X (e 0)) (X (e 1)) (X (e 2)) := by
    have hsum (u v : Fin 3 → ℝ) : u ∘ e + v ∘ e = (u + v) ∘ e := rfl
    change hlawkaDeficit p K (X (e 0) ∘ e) (X (e 1) ∘ e) (X (e 2) ∘ e) = _
    simp only [hlawkaDeficit, hsum, lpNorm_comp_equiv]
  rw [he]
  fin_cases k <;> simp [permutations, tripleDeficit, hlawkaDeficit, Equiv.swap_apply_def,
    add_comm, add_left_comm, add_assoc]

/-- The orbit average over the six simultaneous row-and-column permutations. -/
noncomputable def orbitAverage (X : Triple) : Triple :=
  ∑ k : Fin 6, (1 / 6 : ℝ) • conjugate (permutations k) X

/-- The average diagonal entry of a triple. -/
noncomputable def averageDiagonal (X : Triple) : ℝ := (X 0 0 + X 1 1 + X 2 2) / 3

/-- The average off-diagonal entry of a triple. -/
noncomputable def averageOffDiagonal (X : Triple) : ℝ :=
  (X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) / 6

/-- The orbit average is constant on diagonal and off-diagonal entries. -/
theorem orbitAverage_apply (X : Triple) (j i : Fin 3) :
    orbitAverage X j i = if i = j then averageDiagonal X else averageOffDiagonal X := by
  fin_cases j <;> fin_cases i <;>
    norm_num [orbitAverage, permutations, conjugate, Fin.sum_univ_succ, Equiv.swap_apply_def,
      averageDiagonal, averageOffDiagonal, Fin.ext_iff] <;> ring!

def ClosedCyclicBox (ell u v w : ℝ) (X : Triple) : Prop :=
  ∀ i j, if i=j then -u≤X i j ∧ X i j≤ -ell else v≤X i j ∧ X i j≤w

def TransverseDirection (Z : Triple) : Prop :=
  averageDiagonal Z=0 ∧ averageOffDiagonal Z=0

private theorem average_mem_box {ell u v w : ℝ} {X : Triple} (h : ClosedCyclicBox ell u v w X) :
    ClosedCyclicBox ell u v w (orbitAverage X) := by
  have d0 := h 0 0; have d1 := h 1 1; have d2 := h 2 2
  have a01 := h 0 1; have a02 := h 0 2; have a10 := h 1 0
  have a12 := h 1 2; have a20 := h 2 0; have a21 := h 2 1
  norm_num [Fin.ext_iff] at d0 d1 d2 a01 a02 a10 a12 a20 a21
  intro i j
  by_cases H : i=j
  · simp only [orbitAverage_apply,if_pos H,if_pos H.symm,averageDiagonal]
    constructor <;> linarith only [d0.1,d0.2,d1.1,d1.2,d2.1,d2.2]
  · simp only [orbitAverage_apply,if_neg H,if_neg (Ne.symm H),averageOffDiagonal]
    constructor <;> linarith only [a01.1,a02.1,a10.1,a12.1,a20.1,a21.1,
      a01.2,a02.2,a10.2,a12.2,a20.2,a21.2]

private theorem direction_from_average (X : Triple) : TransverseDirection (X-orbitAverage X) := by
  have off (i j : Fin 3) (h : j≠i) : orbitAverage X i j=averageOffDiagonal X := by
    rw [orbitAverage_apply,if_neg h]
  have diag (i : Fin 3) : orbitAverage X i i=averageDiagonal X := by
    rw [orbitAverage_apply,if_pos rfl]
  constructor
  · simp only [averageDiagonal,Pi.sub_apply,diag]; ring
  · simp only [averageOffDiagonal,Pi.sub_apply,off 0 1 (by decide),
      off 0 2 (by decide),off 1 0 (by decide),off 1 2 (by decide),off 2 0 (by decide),
      off 2 1 (by decide)]
    ring

private theorem box_nonzero {ell u v w : ℝ} (hEll : 0<ell) (hv : 0<v) (hu : u<2*v)
    {Y : Triple} (hY : ClosedCyclicBox ell u v w Y) :
    (∀ j,Y j≠0) ∧ totalTriple Y≠0 ∧ (∀ j,pairTriple Y j≠0) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have H : -u≤Y i i ∧ Y i i≤ -ell := by
      simpa only [if_pos (show i=i from rfl),if_true] using hY i i
    have hi' : Y i i=0 := congrFun hi i
    linarith only [hi',H.2,hEll]
  · intro h
    have H := congrFun h 0
    have h0 := hY 0 0; have h1 := hY 1 0; have h2 := hY 2 0
    norm_num [Fin.ext_iff] at h0 h1 h2
    rw [HlawkaSchatten.DiagonalRealBundle.totalTriple_eq] at H
    change Y 0 0+Y 1 0+Y 2 0=0 at H
    linarith only [H,h0.1,h1.1,h2.1,hu]
  · intro i hi
    have H := congrFun hi i
    have h01 := hY 0 1; have h02 := hY 0 2; have h10 := hY 1 0
    have h12 := hY 1 2; have h20 := hY 2 0; have h21 := hY 2 1
    norm_num [Fin.ext_iff] at h01 h02 h10 h12 h20 h21
    fin_cases i
    · change Y 1 0+Y 2 0=0 at H; linarith only [H,h10.1,h20.1,hv]
    · change Y 0 1+Y 2 1=0 at H; linarith only [H,h01.1,h21.1,hv]
    · change Y 0 2+Y 1 2=0 at H; linarith only [H,h02.1,h12.1,hv]

private theorem box_line {ell u v w : ℝ} {Y X : Triple}
    (hY : ClosedCyclicBox ell u v w Y) (hX : ClosedCyclicBox ell u v w X)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : ClosedCyclicBox ell u v w (Y+t • (X-Y)) := by
  intro i j
  have HY := hY i j
  have HX := hX i j
  have comb : (Y+t • (X-Y)) i j=(1-t)*Y i j+t*X i j := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]; ring
  rw [comb]
  have aux {b c : ℝ} (hy : b≤Y i j ∧ Y i j≤c) (hx : b≤X i j ∧ X i j≤c) :
      b≤(1-t)*Y i j+t*X i j ∧ (1-t)*Y i j+t*X i j≤c := by
    have h := sub_nonneg.mpr ht.2
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left hy.1 h,mul_le_mul_of_nonneg_left hx.1 ht.1],
      by linarith only [mul_le_mul_of_nonneg_left hy.2 h,mul_le_mul_of_nonneg_left hx.2 ht.1]⟩
  split_ifs at HY HX ⊢ <;> exact aux HY HX

private theorem normSlope_add (p : ℝ) (v x y : Fin 3 → ℝ) :
    normSlope p v (x+y)=normSlope p v x+normSlope p v y := by
  simp only [normSlope,powerPair,Pi.add_apply,mul_add,Finset.sum_add_distrib]

private theorem normSlope_smul (p t : ℝ) (v x : Fin 3 → ℝ) :
    normSlope p v (t • x)=t*normSlope p v x := by
  unfold normSlope powerPair
  have H : (∑ i, |v i|^(p-2)*v i*(t • x) i)=t*(∑ i, |v i|^(p-2)*v i*x i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  rw [H]
  ring

private noncomputable def slopeLinear (p K : ℝ) (Y : Triple) : Triple →ₗ[ℝ] ℝ where
  toFun := deficitSlope p K Y
  map_add' Z W := by
    have pair : pairTriple (Z+W)=pairTriple Z+pairTriple W := by
      simpa only [one_smul] using HlawkaSchatten.DiagonalRealBundle.pairTriple_add_smul Z W 1
    have total : totalTriple (Z+W)=totalTriple Z+totalTriple W := by
      simpa only [one_smul] using HlawkaSchatten.DiagonalRealBundle.totalTriple_add_smul Z W 1
    simp only [deficitSlope,pair,total,Pi.add_apply,normSlope_add,Finset.sum_add_distrib]
    ring
  map_smul' t Z := by
    have pair : pairTriple (t • Z)=t • pairTriple Z := by
      ext i j
      fin_cases i <;> simp [pairTriple,mul_add]
    have total : totalTriple (t • Z)=t • totalTriple Z := by
      simp only [totalTriple,Pi.smul_apply,Finset.smul_sum]
    simp only [deficitSlope,pair,total,Pi.smul_apply,normSlope_smul,←Finset.mul_sum,
      RingHom.id_apply,smul_eq_mul]
    ring

private theorem stationary_average {p K ell u v w : ℝ} (hp : 1<p) (hEll : 0<ell)
    (hv : 0<v) (hu : u<2*v) {X Z : Triple} (hX : ClosedCyclicBox ell u v w X)
    (hZ : TransverseDirection Z) : deficitSlope p K (orbitAverage X) Z=0 := by
  let Y := orbitAverage X
  have hNon := box_nonzero hEll hv hu (average_mem_box hX)
  have derivative (W : Triple) : HasDerivAt (fun s : ℝ => tripleDeficit p K (Y+s • W))
      (deficitSlope p K Y W) 0 := by
    have H := HlawkaSchatten.DiagonalRealBundle.hasDerivAt_tripleDeficit_line hp K Y W 0
    simpa using H (by simpa using hNon.1) (by simpa using hNon.2.1) (by simpa using hNon.2.2)
  have hSym (k : Fin 6) : deficitSlope p K Y (conjugate (permutations k) Z)=deficitSlope p K Y Z := by
    let e := permutations k
    have hY : conjugate e Y=Y := by
      ext i j
      change orbitAverage X (e i) (e j)=orbitAverage X i j
      simp only [orbitAverage_apply,e.injective.eq_iff]
    have hF : (fun t : ℝ => tripleDeficit p K (Y+t • conjugate e Z))=
        (fun t : ℝ => tripleDeficit p K (Y+t • Z)) := by
      funext t
      have eq : conjugate e (Y+t • Z)=Y+t • conjugate e Z := by
        have R : conjugate e (Y+t • Z)=conjugate e Y+t • conjugate e Z := rfl
        simpa only [hY] using R
      rw [←eq]
      exact tripleDeficit_conjugate_six p K (Y+t • Z) k
    have H := derivative (conjugate e Z)
    rw [hF] at H
    exact H.unique (derivative Z)
  have hAvg : orbitAverage Z=0 := by
    ext i j
    rw [orbitAverage_apply,hZ.1,hZ.2]
    simp
  have hF (k : Fin 6) : slopeLinear p K Y (conjugate (permutations k) Z)=slopeLinear p K Y Z := hSym k
  have h := congrArg (slopeLinear p K Y) hAvg
  simp only [orbitAverage,map_sum,LinearMap.map_smul,hF,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,map_zero,nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat] at h
  change deficitSlope p K Y Z=0
  change 6*(1/6*deficitSlope p K Y Z)=0 at h
  linarith only [h]

/-- The deficit and its slope along the segment from the cyclic orbit average. -/
theorem orbit_line_derivatives {p K ell u v w : ℝ} (hp : 2<p)
    (hEll : 0<ell) (hv : 0<v) (hu : u<2*v)
    {X : Triple} (hX : ClosedCyclicBox ell u v w X) :
    let Y := orbitAverage X
    let Z := X-Y
    let f := fun t : ℝ ↦ tripleDeficit p K (Y+t • Z)
    let g := fun t : ℝ ↦ deficitSlope p K (Y+t • Z) Z
    f 0=tripleDeficit p K Y ∧ g 0=0 ∧ f 1=tripleDeficit p K X ∧
    ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t ∧
      HasDerivAt g (deficitHessian p K (Y+t • Z) Z) t := by
  dsimp only
  have hp1 : 1<p := by linarith only [hp]
  have hX' : orbitAverage X+(X-orbitAverage X)=X := by abel
  refine ⟨?_,?_,by simpa only [one_smul,hX'],?_⟩
  · simp only [zero_smul,add_zero]
  · simpa only [zero_smul,add_zero] using stationary_average (K:=K) hp1
      hEll hv hu hX (direction_from_average X)
  · intro t ht
    have htBox := box_line (average_mem_box hX) hX ht
    obtain ⟨a,b,c⟩ := box_nonzero hEll hv hu htBox
    exact ⟨HlawkaSchatten.DiagonalRealBundle.hasDerivAt_tripleDeficit_line
      hp1 K (orbitAverage X) (X-orbitAverage X) t a b c,
      HlawkaSchatten.DiagonalRealBundle.hasDerivAt_deficitSlope_line
      hp K (orbitAverage X) (X-orbitAverage X) t a b c⟩

theorem transverse_orbit_difference (X : Triple) : TransverseDirection (X-orbitAverage X) :=
  direction_from_average X

theorem orbit_line_mem_box {ell u v w : ℝ} {X : Triple} (hX : ClosedCyclicBox ell u v w X)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : ClosedCyclicBox ell u v w (orbitAverage X+t • (X-orbitAverage X)) :=
  box_line (average_mem_box hX) hX ht


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def transverseCoordinates (Z : Triple) : Fin 7 → ℝ :=
  ![Z 0 0,Z 1 1,Z 0 1,Z 0 2,Z 1 0,Z 1 2,Z 2 0]

private def entryForm (i j : Fin 3) (k : Fin 7) : ℚ :=
  let e (l : Fin 7) := if k.val=l.val then (1:ℚ) else 0
  let off := -e 2-e 3-e 4-e 5-e 6
  ![![e 0,e 2,e 3],![e 4,e 1,e 5],![e 6,off,-e 0-e 1]] i j

theorem transverse_entry_eq {Z : Triple} (hZ : TransverseDirection Z) (i j : Fin 3) :
    Z i j=∑ k,(entryForm i j k : ℝ)*transverseCoordinates Z k := by
  have hd := hZ.1
  have ho := hZ.2
  unfold averageDiagonal at hd
  unfold averageOffDiagonal at ho
  simp only [Fin.sum_univ_succ,Fin.sum_univ_one]
  fin_cases i <;> fin_cases j <;> norm_num [entryForm,transverseCoordinates,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.vecHead,Matrix.vecTail,Matrix.head_cons,Matrix.tail_cons] <;>
    first | rfl | change Z 2 1 = _; linarith only [ho] | change Z 2 2 = _; linarith only [hd]

def blockRows (X : Triple) : Fin 7 → Fin 3 → ℝ :=
  ![X 0,X 1,X 0+X 1,X 2,X 0+X 2,X 1+X 2,totalTriple X]

def blockRowForm (r : Fin 7) (j : Fin 3) (k : Fin 7) : ℚ :=
   let a := entryForm 0 j k
   let b := entryForm 1 j k
   let c := entryForm 2 j k
   ![a,b,a+b,c,a+c,b+c,a+b+c] r

theorem transverse_block_eq {Z : Triple} (hZ : TransverseDirection Z) (r : Fin 7) (j : Fin 3) :
    blockRows Z r j=∑ k,(blockRowForm r j k : ℝ)*transverseCoordinates Z k := by
  have H (i : Fin 3) := transverse_entry_eq hZ i j
  fin_cases r <;> simp [blockRows,blockRowForm,Matrix.vecHead,Matrix.vecTail,
    HlawkaSchatten.DiagonalRealBundle.totalTriple_eq,Pi.add_apply,Rat.cast_add,add_mul,
    Finset.sum_add_distrib,←H]

theorem block_rows_not_zero {ell u v w : ℝ} (hEll : 0<ell) (hv : 0<v) (hu : u<2*v)
    {Y : Triple} (hY : ClosedCyclicBox ell u v w Y) (r : Fin 7) : blockRows Y r≠0 := by
  have d (i : Fin 3) : Y i i≤ -ell := by
    have H : -u≤Y i i ∧ Y i i≤ -ell := by simpa only [if_pos (show i=i from rfl),if_true] using hY i i
    exact H.2
  have off (i j : Fin 3) (hn : i≠j) : v≤Y i j := by
    have H : v≤Y i j ∧ Y i j≤w := by simpa only [if_neg hn] using hY i j
    exact H.1
  have diag : -u≤Y 0 0 := by
    have H : -u≤Y 0 0 ∧ Y 0 0≤ -ell := by simpa using hY 0 0
    exact H.1
  intro h
  have H (i : Fin 3) : blockRows Y r i=0 := congrFun h i
  fin_cases r
  · have m : Y 0 0=0 := H 0; linarith only [m,d 0,hEll]
  · have m : Y 1 1=0 := H 1; linarith only [m,d 1,hEll]
  · have m : Y 0 2+Y 1 2=0 := H 2; linarith only [m,off 0 2 (by decide),off 1 2 (by decide),hv]
  · have m : Y 2 2=0 := H 2; linarith only [m,d 2,hEll]
  · have m : Y 0 1+Y 2 1=0 := H 1; linarith only [m,off 0 1 (by decide),off 2 1 (by decide),hv]
  · have m : Y 1 0+Y 2 0=0 := H 0; linarith only [m,off 1 0 (by decide),off 2 0 (by decide),hv]
  · have m : totalTriple Y 0=0 := H 0
    rw [HlawkaSchatten.DiagonalRealBundle.totalTriple_eq] at m
    change Y 0 0+Y 1 0+Y 2 0=0 at m
    linarith only [m,diag,off 1 0 (by decide),off 2 0 (by decide),hu]

def signedBlockCoefficient (K : ℝ) : Fin 7 → ℝ :=
  ![2*K-1,2*K-1,-K,2*K-1,-K,-K,1]

theorem deficitHessian_eq_block_sum (p K : ℝ) (Y Z : Triple) :
    deficitHessian p K Y Z=∑ r,signedBlockCoefficient K r*normHessian p (blockRows Y r) (blockRows Z r) := by
  simp only [deficitHessian,Fin.sum_univ_succ,signedBlockCoefficient,blockRows,pairTriple,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  simp only [show (0:Fin 2).succ=(1:Fin 3) by decide,
    show (0:Fin 1).succ.succ=(2:Fin 3) by decide]
  try simp only [add_comm (Y 2) (Y 0),add_comm (Y 1) (Y 0),
    add_comm (Z 2) (Z 0),add_comm (Z 1) (Z 0)]
  ring


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MatrixCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def blockIntervals (X : Fin 3 → Fin 3 → RatInterval) (r : Fin 7) (j : Fin 3) : RatInterval :=
  let a := X 0 j
  let b := X 1 j
  let c := X 2 j
  ![a,b,a.add b,c,a.add c,b.add c,(a.add b).add c] r

theorem blockIntervals_contains {X : Fin 3 → Fin 3 → RatInterval} {Y : Triple}
    (hX : ∀ i j,(X i j).Contains (Y i j)) (r : Fin 7) (j : Fin 3) :
    (blockIntervals X r j).Contains (blockRows Y r j) := by
  fin_cases r
  · exact hX _ _
  · exact hX _ _
  · exact RatInterval.contains_add (hX _ _) (hX _ _)
  · exact hX _ _
  · exact RatInterval.contains_add (hX _ _) (hX _ _)
  · exact RatInterval.contains_add (hX _ _) (hX _ _)
  · change (blockIntervals X 6 j).Contains (totalTriple Y j)
    rw [HlawkaSchatten.DiagonalRealBundle.totalTriple_eq]
    exact RatInterval.contains_add (RatInterval.contains_add (hX _ _) (hX _ _)) (hX _ _)

def negativeBlock (r : Fin 7) : Bool := decide (r=2 ∨ r=4 ∨ r=5)

noncomputable def blockGain (K : ℝ) (r : Fin 7) : ℝ :=
  if negativeBlock r then K else if r=6 then 1 else 2*K-1

def blockGainLit (K : RatInterval) (r : Fin 7) : RatInterval :=
  if negativeBlock r then K else if r=6 then RatInterval.point 1 else
    ⟨2*K.lo-1,2*K.hi-1⟩

theorem blockGain_positive {K : RatInterval} (hK : 1≤K.lo) (r : Fin 7) :
    0≤(blockGainLit K r).lo := by
  unfold blockGainLit
  split_ifs <;> change _ ≤ _ <;> norm_num [RatInterval.point] <;> linarith only [hK]

theorem blockGain_contains {L : RatInterval} {K : ℝ} (hK : L.Contains K) (r : Fin 7) :
    (blockGainLit L r).Contains (blockGain K r) := by
  unfold blockGainLit blockGain
  split_ifs
  · exact hK
  · simpa only [Rat.cast_one] using RatInterval.point_contains 1
  · change (↑(2*L.lo-1):ℝ)≤2*K-1 ∧ 2*K-1≤(↑(2*L.hi-1):ℝ)
    push_cast
    exact ⟨by linarith only [hK.1],by linarith only [hK.2]⟩

theorem signedBlockCoefficient_gain (K : ℝ) (r : Fin 7) :
    signedBlockCoefficient K r=if negativeBlock r then -blockGain K r else blockGain K r := by
  fin_cases r <;> rfl

def midpoint (r : RatInterval) : ℚ := (r.lo+r.hi)/2
def radius (r : RatInterval) : ℚ := (r.hi-r.lo)/2

theorem in_radius {r : RatInterval} {x : ℝ} (h : r.Contains x) : |x-midpoint r|≤radius r := by
  apply abs_le.mpr
  unfold midpoint radius
  push_cast
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

structure TransverseCell where
  bounds : Fin 3 → Fin 3 → RatInterval
  powers : Fin 7 → BlockPowers
  eps : Fin 7 → Fin 3 → ℚ
  rounded : Fin 7 → Fin 7 → ℤ

structure TransverseBlockModel where
  bounds : Fin 7 → Fin 3 → RatInterval
  powers : Fin 7 → BlockPowers
  eps : Fin 7 → Fin 3 → ℚ

def TransverseCell.block (c : TransverseCell) (r : Fin 7) := blockIntervals c.bounds r

def TransverseCell.toBlocks (c : TransverseCell) : TransverseBlockModel := ⟨c.block,c.powers,c.eps⟩

def TransverseBlockModel.crossGainRange (c : TransverseBlockModel) (K : RatInterval) (r : Fin 7)
    (j : Fin 3) : RatInterval := (blockGainLit K r).mulNonneg ((c.powers r).gainRange (c.bounds r) j)

def TransverseBlockModel.rationalGain (c : TransverseBlockModel) (K : RatInterval) (r : Fin 7) (j : Fin 3) : ℚ :=
  let W := c.crossGainRange K r j
  if negativeBlock r then W.hi else W.lo

def TransverseBlockModel.part (c : TransverseBlockModel) (K : RatInterval) (r : Fin 7) (j : Fin 3) :
    Fin 7 → Fin 7 → ℚ :=
  let l := c.bounds r (crossFirst j)
  let h := c.bounds r (crossSecond j)
  crossMatrix (negativeBlock r) (midpoint l) (midpoint h) (radius l) (radius h)
    (c.eps r j) (c.rationalGain K r j) (blockRowForm r (crossFirst j)) (blockRowForm r (crossSecond j))

def TransverseBlockModel.matrix (c : TransverseBlockModel) (K : RatInterval) (i j : Fin 7) : ℚ :=
  ∑ r,∑ l,c.part K r l i j

abbrev TransverseCell.crossGainRange (c : TransverseCell) := c.toBlocks.crossGainRange
abbrev TransverseCell.rationalGain (c : TransverseCell) := c.toBlocks.rationalGain
abbrev TransverseCell.part (c : TransverseCell) := c.toBlocks.part
abbrev TransverseCell.matrix (c : TransverseCell) := c.toBlocks.matrix

def TransverseBlockModel.Valid (c : TransverseBlockModel) (P K : RatInterval) : Prop :=
  2<P.lo ∧ 1≤K.lo ∧ (∀ r,(c.powers r).Valid (c.bounds r) P) ∧
    (∀ r j,0<c.eps r j ∧ c.eps r j≤1)

instance transverseBlockModelValidDecidable (c : TransverseBlockModel) (P K : RatInterval) :
    Decidable (c.Valid P K) := by
  unfold TransverseBlockModel.Valid
  infer_instance

def transverseScale : ℚ := 10^10

def TransverseCell.Valid (c : TransverseCell) (P K : RatInterval) : Prop :=
  2<P.lo ∧ 1≤K.lo ∧
  (∀ r,(c.powers r).Valid (c.block r) P) ∧
  (∀ r j,0<c.eps r j ∧ c.eps r j≤1) ∧
  (∀ i j,c.rounded i j=c.rounded j i) ∧
  (∀ i j,|transverseScale*c.matrix K i j-(c.rounded i j:ℚ)|≤1) ∧
  check 7 (fun i j => c.rounded i j-(if i=j then (7:ℤ) else 0))=true

instance transverseCellValidDecidable (c : TransverseCell) (P K : RatInterval) : Decidable (c.Valid P K) := by
  unfold TransverseCell.Valid
  infer_instance

private theorem quadratic_sum {α : Type*} [Fintype α] {n : ℕ}
    (M : α → Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    quadratic (fun i j => ∑ r,M r i j) x=∑ r,quadratic (M r) x := by
  unfold quadratic
  simp only [Finset.sum_mul]
  calc
    _ = ∑ i,∑ r,∑ j,M r i j*x i*x j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

theorem TransverseBlockModel.lower_bound {c : TransverseBlockModel} {P K : RatInterval}
    (hc : c.Valid P K) {p k : ℝ} (hp : P.Contains p) (hk : K.Contains k)
    {Y : Triple} (hY : ∀ r j,(c.bounds r j).Contains (blockRows Y r j))
    (hne : ∀ r,blockRows Y r≠0) {Z : Triple} (hZ : TransverseDirection Z) :
    (p-1)*quadratic (fun i j => (c.matrix K i j:ℝ)) (transverseCoordinates Z)≤
      deficitHessian p k Y Z := by
  have hp₂ : (2:ℝ)<p := (by exact_mod_cast hc.1 : (2:ℝ)<P.lo).trans_le hp.1
  have hP₀ : 0<P.lo := (by norm_num : (0:ℚ)<2).trans hc.1
  let x := transverseCoordinates Z
  have E (r : Fin 7) (j : Fin 3) : quadratic (fun a b => (c.part K r j a b:ℝ)) x ≤
      signedBlockCoefficient k r * (crossGain p (blockRows Y r) j *
        (blockRows Y r (crossFirst j)*blockRows Z r (crossSecond j)-
          blockRows Y r (crossSecond j)*blockRows Z r (crossFirst j))^2) := by
    let v := blockRows Y r
    have hV (i : Fin 3) : (c.bounds r i).Contains (v i) := hY r i
    have hMag := blockGain_contains hk r
    have hMag₀ := blockGain_positive hc.2.1 r
    have hG := BlockPowers.gain_contains (b:=c.powers r) (hc.2.2.1 r) hV hp hP₀ j
    have hG₀ := BlockPowers.gain_lo_nonneg (hc.2.2.1 r) j
    have hW : (c.crossGainRange K r j).Contains (blockGain k r * crossGain p v j) :=
      RatInterval.contains_mulNonneg hMag hG hMag₀ hG₀
    have hW₀ : (0:ℚ) ≤ (c.crossGainRange K r j).lo := mul_nonneg hMag₀ hG₀
    have hWlo : (0:ℝ) ≤ (c.crossGainRange K r j).lo := by exact_mod_cast hW₀
    have hB₀ : 0≤c.rationalGain K r j := by
      unfold TransverseBlockModel.rationalGain
      split_ifs
      · have : (0:ℝ)≤(c.crossGainRange K r j).hi := hWlo.trans (hW.1.trans hW.2)
        exact_mod_cast this
      · exact hW₀
    have step := crossMatrix_lower_bound
      (negative:=negativeBlock r) (ε:=c.eps r j) (bound:=c.rationalGain K r j)
      (gain:=blockGain k r*crossGain p v j) (blockRowForm r (crossFirst j))
      (blockRowForm r (crossSecond j)) x (in_radius (hV (crossFirst j))) (in_radius (hV (crossSecond j)))
      (hc.2.2.2 r j).1 (hc.2.2.2 r j).2 (hWlo.trans hW.1) hB₀ (by
        unfold TransverseBlockModel.rationalGain
        split_ifs <;> [exact hW.2; exact hW.1])
    change quadratic (fun a b => (c.part K r j a b:ℝ)) x≤_ at step
    rw [← transverse_block_eq hZ r (crossFirst j),← transverse_block_eq hZ r (crossSecond j)] at step
    rw [signedBlockCoefficient_gain]
    change _ ≤ _ * (crossGain p v j * _)
    split_ifs with hn <;> simp only [hn,Bool.false_eq_true,if_true,if_false] at step <;>
      simpa only [v,neg_mul,mul_assoc] using step
  have hDef : deficitHessian p k Y Z=(p-1)*∑ r,∑ j,
      signedBlockCoefficient k r * (crossGain p (blockRows Y r) j *
        (blockRows Y r (crossFirst j)*blockRows Z r (crossSecond j)-
          blockRows Y r (crossSecond j)*blockRows Z r (crossFirst j))^2) := by
    rw [deficitHessian_eq_block_sum]
    have H (r : Fin 7) := normHessian_crossGain hp₂ (hne r) (blockRows Z r)
    simp only [H]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hMatrix : quadratic (fun i j => (c.matrix K i j:ℝ)) x=
      ∑ r,∑ j,quadratic (fun a b => (c.part K r j a b:ℝ)) x := by
    unfold TransverseBlockModel.matrix
    push_cast
    rw [quadratic_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [quadratic_sum]
  rw [hDef,hMatrix]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun j _ => E r j) (by linarith only [hp₂])

theorem TransverseCell.sound {c : TransverseCell} {P K : RatInterval}
    (hc : c.Valid P K) {p k : ℝ} (hp : P.Contains p) (hk : K.Contains k)
    {Y : Triple} (hY : ∀ i j,(c.bounds i j).Contains (Y i j))
    (hne : ∀ r,blockRows Y r≠0) {Z : Triple} (hZ : TransverseDirection Z) :
    0≤deficitHessian p k Y Z := by
  have hp₂ : (2:ℝ)<p := (by exact_mod_cast hc.1 : (2:ℝ)<P.lo).trans_le hp.1
  have hcoeff : c.toBlocks.Valid P K := ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1⟩
  have hLower := c.toBlocks.lower_bound hcoeff hp hk (blockIntervals_contains hY) hne hZ
  have hRounded := integer_padded_quadratic_nonneg (scale:=(transverseScale:ℝ))
    (M:=fun i j => (c.matrix K i j:ℝ)) (by norm_num [transverseScale]) c.rounded
    hc.2.2.2.2.1 (fun i j => by exact_mod_cast hc.2.2.2.2.2.1 i j) hc.2.2.2.2.2.2
      (transverseCoordinates Z)
  exact (mul_nonneg (by linarith only [hp₂]) hRounded).trans hLower


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000

def middleP : RatInterval := ⟨349/100,351/100⟩
def middleK : RatInterval := ⟨25389/20000,27/20⟩

abbrev MiddleBox (X : Triple) := ClosedCyclicBox (113/200) (131/200) (727/1000) (823/1000) X

def middleEntry (i j : Fin 3) : RatInterval :=
  if i=j then ⟨-131/200,-113/200⟩ else ⟨727/1000,823/1000⟩

def halfInterval (r : RatInterval) (b : Bool) : RatInterval :=
  if b then ⟨midpoint r,r.hi⟩ else ⟨r.lo,midpoint r⟩

def middleCellBounds (bits : Fin 3 → Fin 3 → Bool) (i j : Fin 3) : RatInterval :=
  halfInterval (middleEntry i j) (bits i j)

def decodedMiddleCell (code : Fin 512) (i j : Fin 3) : Bool :=
  code.val.testBit (8-(i.val*3+j.val))

end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 14000
set_option maxHeartbeats 20000000
set_option Elab.async false

def middleHessianRepresentative (i : Fin 104) : Fin 512 := Fin.ofNat _ (580581790142969355867696060617024666105321758836200633529120165279791740179083809650578022126274554095666769342602387262139343377268221138595379394381357582311415818216908602884791076542388845924142631391951380681319873752315493687641706464366195842148636532456400294734614676111872 >>> (9*i.val))

end HlawkaSchatten.MiddlePrimal
end

section

open Set
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

private noncomputable def weightPrimitive (t : ℝ) : ℝ := t - t^2/2

private theorem weighted_second_derivative_segment {f g h : ℝ → ℝ} {a b L : ℝ}
    (hab : a≤b) (hb : b≤1)
    (hDeriv : ∀ t ∈ Icc a b, HasDerivAt f (g t) t ∧ HasDerivAt g (h t) t)
    (hBound : ∀ t ∈ Icc a b, L≤h t) :
    L*(weightPrimitive b-weightPrimitive a) ≤
      (f b+(1-b)*g b)-(f a+(1-a)*g a) := by
  let F (t : ℝ) := f t+(1-t)*g t-L*weightPrimitive t
  have hF (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt F ((1-t)*(h t-L)) t := by
    have hi := hasDerivAt_id t
    have hW : HasDerivAt weightPrimitive (1-t) t := by
      apply (hi.sub ((hi.pow 2).div_const 2)).congr_deriv
      simp [id_eq]
    obtain ⟨hd₁,hd₂⟩ := hDeriv t ht
    apply ((hd₁.add ((hi.const_sub 1).mul hd₂)).sub (hW.const_mul L)).congr_deriv
    simp only [id_eq]
    ring
  have hMono : MonotoneOn F (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun t ht ↦ (hF t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hF t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hT : t ∈ Icc a b := interior_subset ht
      rw [(hF t hT).deriv]
      exact mul_nonneg (sub_nonneg.mpr (hT.2.trans hb)) (sub_nonneg.mpr (hBound t hT))
  have h := hMono ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  dsimp only [F] at h
  linarith only [h]

/-- Integrate piecewise constant lower bounds on the second derivative with weight `1-t`. -/
theorem weighted_second_derivative_mesh {f g h : ℝ → ℝ} {n : ℕ} (knot L : ℕ → ℝ)
    (hStart : knot 0=0) (hEnd : knot n=1)
    (hMesh : ∀ i<n, 0≤knot i ∧ knot i≤knot (i+1) ∧ knot (i+1)≤1)
    (hDeriv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t ∧ HasDerivAt g (h t) t)
    (hBound : ∀ i<n, ∀ t ∈ Icc (knot i) (knot (i+1)), L i≤h t) :
    (∑ i ∈ Finset.range n, L i*(weightPrimitive (knot (i+1))-weightPrimitive (knot i))) ≤
      f 1-f 0-g 0 := by
  let P (t : ℝ) := f t+(1-t)*g t
  have hSum := Finset.sum_le_sum (s:=Finset.range n) (fun i hi ↦ by
    have hi' := Finset.mem_range.mp hi
    have hM := hMesh i hi'
    exact weighted_second_derivative_segment hM.2.1 hM.2.2
      (fun t ht ↦ hDeriv t ⟨hM.1.trans ht.1,ht.2.trans hM.2.2⟩) (hBound i hi'))
  change _ ≤ (∑ i ∈ Finset.range n, (P (knot (i+1))-P (knot i))) at hSum
  rw [Finset.sum_range_sub (fun i ↦ P (knot i)),hStart,hEnd] at hSum
  dsimp only [P] at hSum
  linarith only [hSum]

/-- The exact weight of an equal subinterval of `[0,1]` in the Taylor bound. -/
noncomputable def uniformTaylorWeight (n i : ℕ) : ℝ := (2*((n:ℝ)-i)-1)/(2*(n:ℝ)^2)

theorem weighted_second_derivative_uniform {f g h : ℝ → ℝ} {n : ℕ} (hn : 0<n) (L : ℕ → ℝ)
    (hDeriv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t ∧ HasDerivAt g (h t) t)
    (hBound : ∀ i<n, ∀ t ∈ Icc (i/(n:ℝ)) ((i+1:ℕ)/(n:ℝ)), L i≤h t) :
    (∑ i ∈ Finset.range n, L i*uniformTaylorWeight n i) ≤ f 1-f 0-g 0 := by
  have hN : 0<(n:ℝ) := by exact_mod_cast hn
  let knot (i : ℕ) : ℝ := i/(n:ℝ)
  have hMesh (i : ℕ) (hi : i<n) : 0≤knot i ∧ knot i≤knot (i+1) ∧ knot (i+1)≤1 := by
    refine ⟨by dsimp [knot]; positivity, ?_, (div_le_one hN).2 ?_⟩
    · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hN.le
    · exact_mod_cast Nat.succ_le_of_lt hi
  have hSum := weighted_second_derivative_mesh knot L (by simp [knot])
    (by simp [knot,hN.ne']) hMesh hDeriv hBound
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hSum
  intro i _
  congr 1
  unfold uniformTaylorWeight knot weightPrimitive
  push_cast
  field_simp
  ring

theorem weighted_second_derivative_uniform_fin {f g h : ℝ → ℝ} {n : ℕ} (hn : 0<n)
    (L : Fin n → ℝ)
    (hDeriv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t ∧ HasDerivAt g (h t) t)
    (hBound : ∀ i : Fin n, ∀ t ∈ Icc (i.val/(n:ℝ)) ((i.val+1:ℕ)/(n:ℝ)), L i≤h t) :
    (∑ i : Fin n, L i*uniformTaylorWeight n i.val) ≤ f 1-f 0-g 0 := by
  let L' (i : ℕ) := if hi : i<n then L ⟨i,hi⟩ else 0
  have H := weighted_second_derivative_uniform hn L' hDeriv
    (fun i hi t ht ↦ by simpa only [L', dif_pos hi] using hBound ⟨i,hi⟩ t ht)
  rw [← Fin.sum_univ_eq_sum_range] at H
  simpa only [L', dif_pos (Fin.isLt _), Fin.eta] using H


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open Set
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MatrixCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

structure TransverseTaylorCell (n : ℕ) where
  path : Fin n → TransverseBlockModel
  rounded : Fin 7 → Fin 7 → ℤ

def TransverseTaylorCell.weightNumerator {n : ℕ} (i : Fin n) : ℚ := 2*((n:ℚ)-i.val)-1

def TransverseTaylorCell.matrix {n : ℕ} (c : TransverseTaylorCell n) (K : RatInterval)
    (a b : Fin 7) : ℚ :=
  ∑ i : Fin n, weightNumerator i * (c.path i).matrix K a b

def TransverseTaylorCell.Valid {n : ℕ} (c : TransverseTaylorCell n) (P K : RatInterval) : Prop :=
  (∀ i, (c.path i).Valid P K) ∧
  (∀ a b, c.rounded a b=c.rounded b a) ∧
  (∀ a b, |transverseScale*c.matrix K a b-(c.rounded a b:ℚ)|≤1) ∧
  check 7 (fun a b => c.rounded a b-(if a=b then (7:ℤ) else 0))=true

instance transverseTaylorCellValidDecidable {n : ℕ} (c : TransverseTaylorCell n) (P K : RatInterval) :
    Decidable (c.Valid P K) := by
  unfold TransverseTaylorCell.Valid
  infer_instance

private theorem quadratic_weighted_sum {n : ℕ} (w : Fin n → ℝ) (M : Fin n → Fin 7 → Fin 7 → ℝ)
    (x : Fin 7 → ℝ) :
    quadratic (fun a b ↦ ∑ i, w i * M i a b) x = ∑ i, w i * quadratic (M i) x := by
  unfold quadratic
  simp only [Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ a, ∑ i, ∑ b, (w i * M i a b) * x a * x b := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ a, ∑ b, (w i * M i a b) * x a * x b := Finset.sum_comm
    _ = _ := by simp only [mul_assoc]

theorem TransverseTaylorCell.sound {n : ℕ} {c : TransverseTaylorCell n} {P K : RatInterval}
    (hn : 0<n) (hc : c.Valid P K) {p k ell u v w : ℝ} (hp : P.Contains p) (hk : K.Contains k)
    (hp₂ : 2<p) (hell : 0<ell) (hv : 0<v) (hu : u<2*v)
    {X : Triple} (hX : ClosedCyclicBox ell u v w X)
    (hne : ∀ t ∈ Icc (0:ℝ) 1, ∀ r,
      blockRows (orbitAverage X+t • (X-orbitAverage X)) r≠0)
    (hPath : ∀ i : Fin n, ∀ t ∈ Icc (i.val/(n:ℝ)) ((i.val+1:ℕ)/(n:ℝ)), ∀ r j,
      ((c.path i).bounds r j).Contains (blockRows (orbitAverage X+t • (X-orbitAverage X)) r j)) :
    tripleDeficit p k (orbitAverage X)≤tripleDeficit p k X := by
  let Z := X-orbitAverage X
  let x := transverseCoordinates Z
  let L (i : Fin n) := (p-1)*quadratic (fun a b ↦ ((c.path i).matrix K a b:ℝ)) x
  have hQ : 0≤quadratic (fun a b ↦ (c.matrix K a b:ℝ)) x :=
    integer_padded_quadratic_nonneg (scale:=(transverseScale:ℝ))
      (M:=fun a b ↦ (c.matrix K a b:ℝ)) (by norm_num [transverseScale]) c.rounded
      hc.2.1 (fun a b ↦ by exact_mod_cast hc.2.2.1 a b) hc.2.2.2 x
  have hMatrix : quadratic (fun a b ↦ (c.matrix K a b:ℝ)) x =
      ∑ i, (weightNumerator i:ℝ)*quadratic (fun a b ↦ ((c.path i).matrix K a b:ℝ)) x := by
    unfold TransverseTaylorCell.matrix
    push_cast
    exact quadratic_weighted_sum _ _ x
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have hWeighted : 0≤∑ i : Fin n, L i*uniformTaylorWeight n i.val := by
    have he : (∑ i : Fin n, L i*uniformTaylorWeight n i.val) =
        ((p-1)/(2*(n:ℝ)^2))*quadratic (fun a b ↦ (c.matrix K a b:ℝ)) x := by
      rw [hMatrix,Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      unfold L uniformTaylorWeight TransverseTaylorCell.weightNumerator
      push_cast
      ring
    rw [he]
    exact mul_nonneg (div_nonneg (by linarith only [hp₂]) (by positivity)) hQ
  have hD := orbit_line_derivatives (K:=k) hp₂ hell hv hu hX
  dsimp only at hD
  have hBound (i : Fin n) (t : ℝ) (ht : t ∈ Icc (i.val/(n:ℝ)) ((i.val+1:ℕ)/(n:ℝ))) :
      L i ≤ deficitHessian p k (orbitAverage X+t • Z) Z := by
    have ht₀ : (0:ℝ)≤(i.val:ℝ)/n := by positivity
    have ht₁ : ((i.val+1:ℕ):ℝ)/n≤1 := (div_le_one hN).2 (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact (c.path i).lower_bound (hc.1 i) hp hk (hPath i t ht)
      (hne t ⟨ht₀.trans ht.1,ht.2.trans ht₁⟩) (transverse_orbit_difference X)
  have H := hWeighted.trans (weighted_second_derivative_uniform_fin hn L hD.2.2.2 hBound)
  rw [hD.1,hD.2.1,hD.2.2.1,sub_zero] at H
  exact sub_nonneg.mp H

end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

def seamTransverseEntry (ell u v w : ℚ) (i j : Fin 3) : RatInterval :=
  if i=j then ⟨-u,-ell⟩ else ⟨v,w⟩

def seamTransverseGridCell (ell u v w : ℚ) (code : Fin 512) (i j : Fin 3) : RatInterval :=
  halfInterval (seamTransverseEntry ell u v w i j) (decodedMiddleCell code i j)

def SeamIntegratedGrowthOn (ell u v w : ℚ) (P M : RatInterval) (K : Fin 2 → RatInterval)
    (B : Fin 3 → Fin 3 → RatInterval) : Prop :=
  ∀ {p : ℝ}, P.Contains p → ∀ {Y : Triple},
    (∀ i j,(B i j).Contains (Y i j)) → M.Contains (averageOffDiagonal Y) →
    ClosedCyclicBox ell u v w Y → ∀ (j : Fin 2),
      tripleDeficit p (K j).lo (orbitAverage Y)≤tripleDeficit p (K j).lo Y

def SeamIntegratedDiagGrowthOn (ell u v w : ℚ) (P M D : RatInterval) (K : Fin 2 → RatInterval)
    (B : Fin 3 → Fin 3 → RatInterval) : Prop :=
  ∀ {p : ℝ}, P.Contains p → ∀ {Y : Triple},
    (∀ i j,(B i j).Contains (Y i j)) → M.Contains (averageOffDiagonal Y) →
    D.Contains (averageDiagonal Y) → ClosedCyclicBox ell u v w Y → ∀ (j : Fin 2),
      tripleDeficit p (K j).lo (orbitAverage Y)≤tripleDeficit p (K j).lo Y

end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open Set
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MatrixCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def seamTransverseGram (i j : Fin 7) : ℤ :=
  (if i.val=j.val then 1 else 0) + (if i.val<2 ↔ j.val<2 then 1 else 0)

def seamTransverseSquares (Z : Triple) : ℝ := ∑ i, ∑ j, (Z i j)^2

theorem seamTransverseGram_eq {Z : Triple} (hZ : TransverseDirection Z) :
    quadratic (fun i j ↦ (seamTransverseGram i j:ℝ)) (transverseCoordinates Z) =
      seamTransverseSquares Z := by
  have hd := hZ.1
  have ho := hZ.2
  unfold averageDiagonal at hd
  unfold averageOffDiagonal at ho
  have hdiag : Z 2 2 = -Z 0 0-Z 1 1 := by linarith only [hd]
  have hoff : Z 2 1 = -Z 0 1-Z 0 2-Z 1 0-Z 1 2-Z 2 0 := by linarith only [ho]
  norm_num [quadratic,seamTransverseGram,seamTransverseSquares,transverseCoordinates,
    Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]
  rw [hdiag,hoff]
  ring

def TransverseTaylorCell.ShiftValid {n : ℕ} (c : TransverseTaylorCell n)
    (P K : RatInterval) (g : ℤ) : Prop :=
  (∀ i, (c.path i).Valid P K) ∧ 0≤g ∧
  (∀ a b, c.rounded a b=c.rounded b a) ∧
  (∀ a b, |transverseScale*c.matrix K a b-(c.rounded a b:ℚ)|≤1) ∧
  check 7 (fun a b => c.rounded a b+g*seamTransverseGram a b-(if a=b then (7:ℤ) else 0))=true

instance transverseTaylorCellShiftValidDecidable {n : ℕ} (c : TransverseTaylorCell n)
    (P K : RatInterval) (g : ℤ) : Decidable (c.ShiftValid P K g) := by
  unfold TransverseTaylorCell.ShiftValid
  infer_instance

private theorem seam_weighted_quadratic {n : ℕ} (w : Fin n → ℝ)
    (M : Fin n → Fin 7 → Fin 7 → ℝ) (x : Fin 7 → ℝ) :
    quadratic (fun a b ↦ ∑ i, w i * M i a b) x = ∑ i, w i * quadratic (M i) x := by
  unfold quadratic
  simp only [Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ a, ∑ i, ∑ b, (w i * M i a b) * x a * x b := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ a, ∑ b, (w i * M i a b) * x a * x b := Finset.sum_comm
    _ = _ := by simp only [mul_assoc]

theorem TransverseTaylorCell.sound_shifted {n : ℕ} {c : TransverseTaylorCell n}
    {P K : RatInterval} {g : ℤ} (hn : 0<n) (hc : c.ShiftValid P K g)
    {p k ell u v w budget V : ℝ} (hp : P.Contains p) (hk : K.Contains k)
    (hp₂ : 2<p) (hell : 0<ell) (hv : 0<v) (hu : u<2*v)
    {X : Triple} (hX : ClosedCyclicBox ell u v w X)
    (hV : seamTransverseSquares (X-orbitAverage X) ≤ V)
    (hCost : ((P.hi:ℝ)-1)*(g:ℝ)*V ≤ budget*(2*(n:ℝ)^2*(transverseScale:ℝ)))
    (hne : ∀ t ∈ Icc (0:ℝ) 1, ∀ r,
      blockRows (orbitAverage X+t • (X-orbitAverage X)) r≠0)
    (hPath : ∀ i : Fin n, ∀ t ∈ Icc (i.val/(n:ℝ)) ((i.val+1:ℕ)/(n:ℝ)), ∀ r j,
      ((c.path i).bounds r j).Contains (blockRows (orbitAverage X+t • (X-orbitAverage X)) r j)) :
    tripleDeficit p k (orbitAverage X)-budget ≤ tripleDeficit p k X := by
  let Z := X-orbitAverage X
  let x := transverseCoordinates Z
  let S := (transverseScale:ℝ)
  let A (i j : Fin 7) : ℤ := c.rounded i j+g*seamTransverseGram i j
  let M (i j : Fin 7) : ℝ := (c.matrix K i j:ℝ)
  let G (i j : Fin 7) : ℝ := (seamTransverseGram i j:ℝ)
  let L (i : Fin n) := (p-1)*quadratic (fun a b ↦ ((c.path i).matrix K a b:ℝ)) x
  have hSym (i j) : A i j=A j i := by
    simp only [A,hc.2.2.1 i j]
    have h : seamTransverseGram i j = seamTransverseGram j i := by
      simp only [seamTransverseGram,eq_comm,iff_comm]
    rw [h]
  have hRound (i j) : |1*(S*M i j+(g:ℝ)*G i j)-(A i j:ℝ)|≤1 := by
    simp only [one_mul,A,G,Int.cast_add,Int.cast_mul,add_sub_add_right_eq_sub]
    have H : |S*M i j-(c.rounded i j:ℝ)|≤1 := by
      dsimp [S,M]
      exact_mod_cast hc.2.2.2.1 i j
    exact H
  have hQ := integer_padded_quadratic_nonneg (scale:=(1:ℝ)) (by norm_num)
    (fun i j ↦ S*M i j+(g:ℝ)*G i j) A hSym hRound hc.2.2.2.2 x
  have hForm : quadratic (fun i j ↦ S*M i j+(g:ℝ)*G i j) x =
      S*quadratic M x+(g:ℝ)*quadratic G x := by
    simp only [quadratic,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  have hGram : quadratic G x = seamTransverseSquares Z :=
    seamTransverseGram_eq (transverse_orbit_difference X)
  rw [hForm,hGram] at hQ
  have hQ' : -((g:ℝ)*seamTransverseSquares Z) ≤ S*quadratic M x := by linarith only [hQ]
  have hNonneg : (0:ℝ)≤g := by exact_mod_cast hc.2.1
  have hSquares0 : 0≤seamTransverseSquares Z :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hV0 : 0≤V := hSquares0.trans hV
  have hLoss : (p-1)*((g:ℝ)*seamTransverseSquares Z) ≤ budget*(2*(n:ℝ)^2*S) := by
    have hpp : p-1≤(P.hi:ℝ)-1 := sub_le_sub_right hp.2 1
    calc
      _ ≤ (p-1)*((g:ℝ)*V) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hV hNonneg) (by linarith only [hp₂])
      _ ≤ ((P.hi:ℝ)-1)*((g:ℝ)*V) := mul_le_mul_of_nonneg_right hpp (mul_nonneg hNonneg hV0)
      _ ≤ _ := by simpa only [S,mul_assoc] using hCost
  have hMatrix : quadratic M x =
      ∑ i, (TransverseTaylorCell.weightNumerator i:ℝ)*
        quadratic (fun a b ↦ ((c.path i).matrix K a b:ℝ)) x := by
    dsimp [M,TransverseTaylorCell.matrix]
    push_cast
    exact seam_weighted_quadratic _ _ x
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have hS : 0<S := by norm_num [S,transverseScale]
  have hWeightedEq : (∑ i : Fin n, L i*uniformTaylorWeight n i.val) =
      (p-1)/(2*(n:ℝ)^2)*quadratic M x := by
    rw [hMatrix,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    unfold L uniformTaylorWeight TransverseTaylorCell.weightNumerator
    push_cast
    ring
  have hWeighted : -budget≤∑ i : Fin n, L i*uniformTaylorWeight n i.val := by
    rw [hWeightedEq,show (p-1)/(2*(n:ℝ)^2)*quadratic M x =
      ((p-1)*(S*quadratic M x))/(2*(n:ℝ)^2*S) by field_simp [hN.ne',hS.ne']]
    apply (le_div_iff₀ (by positivity)).2
    have H := mul_le_mul_of_nonneg_left hQ' (show 0≤p-1 by linarith only [hp₂])
    linarith only [hLoss,H]
  have hD := orbit_line_derivatives (K:=k) hp₂ hell hv hu hX
  dsimp only at hD
  have hBound (i : Fin n) (t : ℝ) (ht : t ∈ Icc (i.val/(n:ℝ)) ((i.val+1:ℕ)/(n:ℝ))) :
      L i ≤ deficitHessian p k (orbitAverage X+t • Z) Z := by
    have ht₀ : (0:ℝ)≤(i.val:ℝ)/n := by positivity
    have ht₁ : ((i.val+1:ℕ):ℝ)/n≤1 := (div_le_one hN).2 (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact (c.path i).lower_bound (hc.1 i) hp hk (hPath i t ht)
      (hne t ⟨ht₀.trans ht.1,ht.2.trans ht₁⟩) (transverse_orbit_difference X)
  have H := hWeighted.trans (weighted_second_derivative_uniform_fin hn L hD.2.2.2 hBound)
  rw [hD.1,hD.2.1,hD.2.2.1,sub_zero] at H
  linarith only [H]

theorem seam_cyclic_deficit_nonneg_of_slack {p lo hi budget : ℝ} {X : Triple}
    (hlo : lo≤cyclicConstant p) (hhi : cyclicConstant p≤hi)
    (hAvg : budget≤tripleDeficit p (cyclicConstant p) (orbitAverage X))
    (hL : tripleDeficit p lo (orbitAverage X)-budget≤tripleDeficit p lo X)
    (hU : tripleDeficit p hi (orbitAverage X)-budget≤tripleDeficit p hi X) :
    0≤tripleDeficit p (cyclicConstant p) X := by
  let K := cyclicConstant p
  let gap (k : ℝ) := tripleDeficit p k X-tripleDeficit p k (orbitAverage X)+budget
  have hL' : 0≤gap lo := by unfold gap; linarith only [hL]
  have hU' : 0≤gap hi := by unfold gap; linarith only [hU]
  have H : 0≤gap K := by
    rcases lt_or_eq_of_le (hlo.trans hhi) with h | h
    · have hMix : (hi-lo)*gap K=(hi-K)*gap lo+(K-lo)*gap hi := by
        unfold gap tripleDeficit hlawkaDeficit
        ring
      have hG : 0≤(hi-lo)*gap K := by
        rw [hMix]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr hhi) hL') (mul_nonneg (sub_nonneg.mpr hlo) hU')
      exact nonneg_of_mul_nonneg_right hG (sub_pos.mpr h)
    · have he : K=lo := le_antisymm (hhi.trans h.ge) hlo
      rwa [he]
  unfold gap at H
  exact le_trans (sub_nonneg.mpr hAvg) (by linarith only [H])

private theorem seam_variance_le {n : ℕ} (z : Fin n → ℝ) {μ a b : ℝ}
    (hsum : ∑ i, z i = (n:ℝ)*μ) (hz : ∀ i, a≤z i ∧ z i≤b) :
    (∑ i,(z i-μ)^2)≤(n:ℝ)*(b-a)^2/4 := by
  let mid := (a+b)/2
  have hzero : ∑ i, (z i-μ) = 0 := by
    simp [Finset.sum_sub_distrib,hsum,nsmul_eq_mul]
  have hpoint (i : Fin n) : (z i-mid)^2 = (z i-μ)^2+2*(μ-mid)*(z i-μ)+(μ-mid)^2 := by ring
  have hsumMid : (∑ i,(z i-mid)^2) = (∑ i,(z i-μ)^2)+(n:ℝ)*(μ-mid)^2 := by
    simp only [hpoint,Finset.sum_add_distrib,←Finset.mul_sum,hzero,mul_zero,add_zero,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hmax (i : Fin n) : (z i-mid)^2 ≤ (b-a)^2/4 := by
    dsimp [mid]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hz i).1) (sub_nonneg.mpr (hz i).2)]
  have htotal := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ hmax i)
  rw [hsumMid] at htotal
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at htotal
  nlinarith only [htotal,mul_nonneg (Nat.cast_nonneg n) (sq_nonneg (μ-mid))]

theorem seamTransverseSquares_le_box {ell u v w : ℝ} {X : Triple}
    (hX : ClosedCyclicBox ell u v w X) :
    seamTransverseSquares (X-orbitAverage X) ≤ (3*(u-ell)^2+6*(w-v)^2)/4 := by
  let d (i : Fin 3) := X i i
  let o : Fin 6 → ℝ := ![X 0 1,X 0 2,X 1 0,X 1 2,X 2 0,X 2 1]
  have hdsum : ∑ i, d i = (3:ℝ)*averageDiagonal X := by
    simp [d,averageDiagonal,Fin.sum_univ_succ]
    ring
  have hosum : ∑ i, o i = (6:ℝ)*averageOffDiagonal X := by
    simp [o,averageOffDiagonal,Fin.sum_univ_succ]
    ring
  have hd (i : Fin 3) : -u≤d i ∧ d i≤ -ell := by simpa [d] using hX i i
  have ho (i : Fin 6) : v≤o i ∧ o i≤w := by
    fin_cases i
    · simpa [o] using hX 0 1
    · simpa [o] using hX 0 2
    · simpa [o] using hX 1 0
    · simpa [o] using hX 1 2
    · simpa [o] using hX 2 0
    · simpa [o] using hX 2 1
  have hdVar := seam_variance_le d hdsum hd
  have hoVar := seam_variance_le o hosum ho
  have hSquares : seamTransverseSquares (X-orbitAverage X) =
      (∑ i, (d i-averageDiagonal X)^2)+(∑ i, (o i-averageOffDiagonal X)^2) := by
    simp [seamTransverseSquares,Pi.sub_apply,orbitAverage_apply,Fin.sum_univ_succ,d,o]
    ring
  rw [hSquares]
  nlinarith only [hdVar,hoVar]


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.Threshold HlawkaSchatten.MatrixCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

def SeamIntegratedDiagSlackOn (ell u v w : ℚ) (P M D K : RatInterval) (budget : ℝ)
    (B : Fin 3 → Fin 3 → RatInterval) : Prop :=
  ∀ {p k : ℝ}, P.Contains p → K.Contains k → ∀ {Y : Triple},
    (∀ i j,(B i j).Contains (Y i j)) → M.Contains (averageOffDiagonal Y) →
    D.Contains (averageDiagonal Y) → ClosedCyclicBox ell u v w Y →
    tripleDeficit p k (orbitAverage Y)-budget≤tripleDeficit p k Y

private theorem seamTaylorMatrix_swap {n : ℕ} (c : TransverseTaylorCell n)
    (K : RatInterval) (a b : Fin 7) : c.matrix K a b=c.matrix K b a := by
  unfold TransverseTaylorCell.matrix
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  unfold TransverseBlockModel.matrix
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro l _
  unfold TransverseBlockModel.part crossMatrix rankOne
  ring

theorem TransverseTaylorCell.shiftValid_of_upper_rounding {n : ℕ} {c : TransverseTaylorCell n}
    {P K : RatInterval} {g : ℤ} (hPath : ∀ i, (c.path i).Valid P K) (hg : 0≤g)
    (hSymm : ∀ a b,c.rounded a b=c.rounded b a)
    (hRound : ∀ a b,a≤b → |transverseScale*c.matrix K a b-(c.rounded a b:ℚ)|≤1)
    (hCheck : check 7 (fun a b => c.rounded a b+g*seamTransverseGram a b-
      (if a=b then (7:ℤ) else 0))=true) : c.ShiftValid P K g := by
  refine ⟨hPath,hg,hSymm,?_,hCheck⟩
  intro a b
  rcases le_total a b with hab | hba
  · exact hRound a b hab
  · rw [seamTaylorMatrix_swap c K a b,hSymm a b]
    exact hRound b a hba


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5500000

def transverseOrbitBox (B : Fin 3 → Fin 3 → RatInterval) (M : RatInterval) :
    Fin 3 → Fin 3 → RatInterval :=
  fun i j => if i=j then (((B 0 0).add (B 1 1)).add (B 2 2)).scale (1/3) else M

theorem transverseOrbitBox_contains {B : Fin 3 → Fin 3 → RatInterval} {M : RatInterval}
    {Y : Triple} (hY : ∀ i j,(B i j).Contains (Y i j))
    (hM : M.Contains (averageOffDiagonal Y)) :
    ∀ i j,(transverseOrbitBox B M i j).Contains (orbitAverage Y i j) := by
  intro i j
  rw [transverseOrbitBox,orbitAverage_apply]
  by_cases h : i=j
  · rw [if_pos h,if_pos h.symm]
    have H := RatInterval.contains_scale
      (RatInterval.contains_add (RatInterval.contains_add (hY 0 0) (hY 1 1)) (hY 2 2)) (1/3)
    convert H using 1
    unfold averageDiagonal
    push_cast
    ring
  · simp only [if_neg h,if_neg (Ne.symm h)]
    exact hM

private theorem transverse_affine_interval {c d t a b : ℝ} (ha : a≤t) (hb : t≤b) :
    min (c+a*d) (c+b*d)≤c+t*d ∧ c+t*d≤max (c+a*d) (c+b*d) := by
  rcases le_total (0:ℝ) d with h | h
  · exact ⟨(min_le_left _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha h)),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb h)).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right hb h)),
      (add_le_add le_rfl (mul_le_mul_of_nonpos_right ha h)).trans (le_max_left _ _)⟩

def transverseChordHull (A B T : RatInterval) : RatInterval :=
  let low (t : ℚ) := (1-t)*A.lo+t*B.lo
  let high (t : ℚ) := (1-t)*A.hi+t*B.hi
  ⟨min (low T.lo) (low T.hi),max (high T.lo) (high T.hi)⟩

theorem transverseChordHull_contains {A B T : RatInterval} {x y t : ℝ}
    (hx : A.Contains x) (hy : B.Contains y) (ht : T.Contains t) (h0 : 0≤t) (h1 : t≤1) :
    (transverseChordHull A B T).Contains ((1-t)*x+t*y) := by
  have hC := sub_nonneg.mpr h1
  have lower := add_le_add (mul_le_mul_of_nonneg_left hx.1 hC) (mul_le_mul_of_nonneg_left hy.1 h0)
  have upper := add_le_add (mul_le_mul_of_nonneg_left hx.2 hC) (mul_le_mul_of_nonneg_left hy.2 h0)
  have L := (transverse_affine_interval (c:=(A.lo:ℝ)) (d:=(B.lo:ℝ)-A.lo) ht.1 ht.2).1
  have U := (transverse_affine_interval (c:=(A.hi:ℝ)) (d:=(B.hi:ℝ)-A.hi) ht.1 ht.2).2
  have E (u v s : ℝ) : u+s*(v-u)=(1-s)*u+s*v := by ring
  simp only [E] at L U
  unfold RatInterval.Contains transverseChordHull
  push_cast
  exact ⟨L.trans lower,upper.trans U⟩

def transversePathBlockIntervals (B : Fin 3 → Fin 3 → RatInterval) (M T : RatInterval)
    (r : Fin 7) (j : Fin 3) : RatInterval :=
  transverseChordHull (blockIntervals (transverseOrbitBox B M) r j) (blockIntervals B r j) T

theorem transverse_blockRows_orbit_line (Y : Triple) (t : ℝ) (r : Fin 7) (j : Fin 3) :
    blockRows (orbitAverage Y+t • (Y-orbitAverage Y)) r j =
      (1-t)*blockRows (orbitAverage Y) r j+t*blockRows Y r j := by
  fin_cases r <;>
    simp [blockRows,HlawkaSchatten.DiagonalRealBundle.totalTriple_eq,Pi.add_apply,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul,Matrix.vecHead,Matrix.vecTail] <;> ring

theorem transversePathBlockIntervals_contains
    {B : Fin 3 → Fin 3 → RatInterval} {M T : RatInterval} {Y : Triple} {t : ℝ}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y))
    (ht : T.Contains t) (h0 : 0≤t) (h1 : t≤1) (r : Fin 7) (j : Fin 3) :
    (transversePathBlockIntervals B M T r j).Contains
      (blockRows (orbitAverage Y+t • (Y-orbitAverage Y)) r j) := by
  rw [transverse_blockRows_orbit_line]
  exact transverseChordHull_contains (blockIntervals_contains (transverseOrbitBox_contains hY hM) r j)
    (blockIntervals_contains hY r j) ht h0 h1

def transverseMeshInterval {n : ℕ} (i : Fin n) : RatInterval :=
  ⟨(i.val:ℚ)/n,((i.val:ℚ)+1)/n⟩

def transverseEntrySplit (B : Fin 3 → Fin 3 → RatInterval) (i j : Fin 3)
    (right : Bool) : Fin 3 → Fin 3 → RatInterval :=
  let c := ((B i j).lo+(B i j).hi)/2
  fun a b => if a=i ∧ b=j then
    if right then ⟨c,(B i j).hi⟩ else ⟨(B i j).lo,c⟩
  else B a b

theorem transverseEntrySplit_covers {B : Fin 3 → Fin 3 → RatInterval} {Y : Triple}
    (hY : ∀ a b,(B a b).Contains (Y a b)) (i j : Fin 3) :
    ∃ right,∀ a b,(transverseEntrySplit B i j right a b).Contains (Y a b) := by
  let c : ℚ := ((B i j).lo+(B i j).hi)/2
  rcases le_total (Y i j) (c:ℝ) with h | h
  · refine ⟨false,fun a b => ?_⟩
    by_cases e : a=i ∧ b=j
    · rcases e with ⟨rfl,rfl⟩
      simpa [transverseEntrySplit,RatInterval.Contains,c] using And.intro (hY a b).1 h
    · simpa only [transverseEntrySplit,if_neg e] using hY a b
  · refine ⟨true,fun a b => ?_⟩
    by_cases e : a=i ∧ b=j
    · rcases e with ⟨rfl,rfl⟩
      simpa [transverseEntrySplit,RatInterval.Contains,c] using And.intro h (hY a b).2
    · simpa only [transverseEntrySplit,if_neg e] using hY a b


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000

private abbrev Entry := Fin 3 × Fin 3
private abbrev Box := Fin 3 → Fin 3 → RatInterval

private def offPositions : Finset Entry := Finset.univ.filter (fun ij => ij.1≠ij.2)

private def maskRows (r : Fin 7) : Finset (Fin 3) :=
  ![{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}] r

private def selected (r : Fin 7) (j : Fin 3) : Finset Entry :=
  (((maskRows r).erase j).map ⟨fun i => (i,j),fun _ _ h => congrArg Prod.fst h⟩)

private theorem selected_off (r : Fin 7) (j : Fin 3) : selected r j ⊆ offPositions := by
  intro i hi
  rcases Finset.mem_map.mp hi with ⟨k,hk,rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_erase.mp hk).1⟩

private def entriesSum (Y : Triple) (S : Finset Entry) : ℝ :=
  ∑ i ∈ S, Y i.1 i.2

private def entriesRange (B : Box) (S : Finset Entry) : RatInterval :=
  ⟨∑ i ∈ S,(B i.1 i.2).lo, ∑ i ∈ S,(B i.1 i.2).hi⟩

private theorem entriesRange_contains {B : Box} {Y : Triple}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (S : Finset Entry) :
    (entriesRange B S).Contains (entriesSum Y S) := by
  unfold entriesRange entriesSum RatInterval.Contains
  push_cast
  exact ⟨Finset.sum_le_sum (fun i _ => (hY i.1 i.2).1),
    Finset.sum_le_sum (fun i _ => (hY i.1 i.2).2)⟩

private theorem offSum_eq (Y : Triple) : entriesSum Y offPositions=6*averageOffDiagonal Y := by
  unfold entriesSum offPositions averageOffDiagonal
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_three]
  simp only [if_neg (by decide : (0:Fin 3)≠2),if_neg (by decide : (1:Fin 3)≠2),
    if_neg (by decide : (2:Fin 3)≠0),if_neg (by decide : (2:Fin 3)≠1)]
  ring

private def totalOffRange (B : Box) (M : RatInterval) : RatInterval :=
  let all := entriesRange B offPositions
  ⟨max (6*M.lo) all.lo,min (6*M.hi) all.hi⟩

private theorem totalOff_contains {B : Box} {M : RatInterval} {Y : Triple}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y)) :
    (totalOffRange B M).Contains (entriesSum Y offPositions) := by
  have H := entriesRange_contains hY offPositions
  have L : (6:ℝ)*M.lo≤entriesSum Y offPositions := by
    rw [offSum_eq]
    exact mul_le_mul_of_nonneg_left hM.1 (by norm_num)
  have U : entriesSum Y offPositions≤(6:ℝ)*M.hi := by
    rw [offSum_eq]
    exact mul_le_mul_of_nonneg_left hM.2 (by norm_num)
  unfold totalOffRange RatInterval.Contains
  push_cast
  exact ⟨max_le L H.1,le_min U H.2⟩

private def offSubsetRange (B : Box) (S : Finset Entry) (T : RatInterval) : RatInterval :=
  let given := entriesRange B S
  let other := entriesRange B (offPositions \ S)
  ⟨max given.lo (T.lo-other.hi),min given.hi (T.hi-other.lo)⟩

private theorem offSubsetRange_contains {B : Box} {T : RatInterval} {Y : Triple} {S : Finset Entry}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hs : S⊆offPositions)
    (hT : T.Contains (entriesSum Y offPositions)) :
    (offSubsetRange B S T).Contains (entriesSum Y S) := by
  have H := entriesRange_contains hY S
  have G := entriesRange_contains hY (offPositions \ S)
  have E : entriesSum Y (offPositions \ S)+entriesSum Y S=entriesSum Y offPositions :=
    Finset.sum_sdiff hs
  unfold offSubsetRange RatInterval.Contains
  push_cast
  exact ⟨max_le H.1 (by linarith only [G.2,hT.1,E]),le_min H.2 (by linarith only [G.1,hT.2,E])⟩

private theorem blockRows_eq_sums (Y : Triple) (r : Fin 7) (j : Fin 3) :
    blockRows Y r j=∑ i ∈ maskRows r,Y i j := by
  fin_cases r <;>
    simp [blockRows,maskRows,Matrix.vecHead,Matrix.vecTail,Pi.add_apply,
      HlawkaSchatten.DiagonalRealBundle.totalTriple_eq] <;> ring

private theorem blockRows_eq_diag_off (Y : Triple) (r : Fin 7) (j : Fin 3) :
    blockRows Y r j=(if j∈maskRows r then Y j j else 0)+entriesSum Y (selected r j) := by
  rw [blockRows_eq_sums]
  simp only [entriesSum,selected,Finset.sum_map]
  by_cases h : j∈maskRows r
  · rw [if_pos h,add_comm]
    exact (Finset.sum_erase_add (maskRows r) (fun z => Y z j) h).symm
  · simp only [if_neg h,zero_add,Finset.erase_eq_self.mpr h]
    rfl

private def diagAverageRange (B : Box) : RatInterval :=
  (((B 0 0).add (B 1 1)).add (B 2 2)).scale (1/3)

private theorem diagAverage_contains {B : Box} {Y : Triple} (hY : ∀ i j,(B i j).Contains (Y i j)) :
    (diagAverageRange B).Contains (averageDiagonal Y) := by
  unfold diagAverageRange
  have H := RatInterval.contains_scale
    (RatInterval.contains_add (RatInterval.contains_add (hY 0 0) (hY 1 1)) (hY 2 2)) (1/3)
  convert H using 1
  unfold averageDiagonal
  push_cast
  ring

private def meanFromTotal (T : RatInterval) : RatInterval := T.scale (1/6)

private theorem meanFromTotal_contains {T : RatInterval} {Y : Triple} (hT : T.Contains (entriesSum Y offPositions)) :
    (meanFromTotal T).Contains (averageOffDiagonal Y) := by
  unfold meanFromTotal
  have H := RatInterval.contains_scale hT (1/6)
  rw [offSum_eq] at H
  convert H using 1
  push_cast
  ring

private def coupledPathBlocksFrom (B : Box) (D M T : RatInterval) (r : Fin 7) (j : Fin 3) : RatInterval :=
  let S := selected r j
  let off := totalOffRange B M
  let diag0 := if j∈maskRows r then D else RatInterval.point 0
  let diag1 := if j∈maskRows r then B j j else RatInterval.point 0
  let origin := diag0.add ((meanFromTotal off).scale (S.card:ℚ))
  let target := diag1.add (offSubsetRange B S off)
  transverseChordHull origin target T

private theorem coupledPathBlocksFrom_contains
    {B : Box} {D M T : RatInterval} {Y : Triple} {t : ℝ}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y))
    (hD : D.Contains (averageDiagonal Y))
    (ht : T.Contains t) (h0 : 0≤t) (h1 : t≤1) (r : Fin 7) (j : Fin 3) :
    (coupledPathBlocksFrom B D M T r j).Contains
      (blockRows (orbitAverage Y+t • (Y-orbitAverage Y)) r j) := by
  have hT := totalOff_contains hY hM
  have hS := offSubsetRange_contains hY (selected_off r j) hT
  have offMean := meanFromTotal_contains hT
  have hScale := RatInterval.contains_scale offMean ((selected r j).card:ℚ)
  have hOff (i : Entry) (hi : i∈selected r j) : orbitAverage Y i.1 i.2=averageOffDiagonal Y := by
    have h := (Finset.mem_filter.mp (selected_off r j hi)).2
    rw [orbitAverage_apply,if_neg (Ne.symm h)]
  have hOffsum : entriesSum (orbitAverage Y) (selected r j)=
      (((selected r j).card:ℚ):ℝ)*averageOffDiagonal Y := by
    unfold entriesSum
    rw [Finset.sum_congr rfl (fun i hi => hOff i hi)]
    simp
  rw [transverse_blockRows_orbit_line,blockRows_eq_diag_off Y,blockRows_eq_diag_off (orbitAverage Y),hOffsum]
  unfold coupledPathBlocksFrom
  by_cases hh : j∈maskRows r
  · simp only [if_pos hh,orbitAverage_apply]
    exact transverseChordHull_contains (RatInterval.contains_add hD hScale)
      (RatInterval.contains_add (hY j j) hS) ht h0 h1
  · simp only [if_neg hh]
    have hZero : (RatInterval.point 0).Contains (0:ℝ) := by
      simpa only [Rat.cast_zero] using RatInterval.point_contains (0:ℚ)
    exact transverseChordHull_contains (RatInterval.contains_add hZero hScale)
      (RatInterval.contains_add hZero hS) ht h0 h1

def transverseCoupledPathBlocks (B : Box) (M T : RatInterval) (r : Fin 7) (j : Fin 3) : RatInterval :=
  coupledPathBlocksFrom B (diagAverageRange B) M T r j

theorem transverseCoupledPathBlocks_contains
    {B : Box} {M T : RatInterval} {Y : Triple} {t : ℝ}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y))
    (ht : T.Contains t) (h0 : 0≤t) (h1 : t≤1) (r : Fin 7) (j : Fin 3) :
    (transverseCoupledPathBlocks B M T r j).Contains
      (blockRows (orbitAverage Y+t • (Y-orbitAverage Y)) r j) :=
  coupledPathBlocksFrom_contains hY hM (diagAverage_contains hY) ht h0 h1 r j

def transverseCoupledDiagonalPathBlocks (B : Box) (D M T : RatInterval)
    (r : Fin 7) (j : Fin 3) : RatInterval :=
  let J := diagAverageRange B
  coupledPathBlocksFrom B ⟨max D.lo J.lo,min D.hi J.hi⟩ M T r j

theorem transverseCoupledDiagonalPathBlocks_contains
    {B : Box} {D M T : RatInterval} {Y : Triple} {t : ℝ}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y))
    (hD : D.Contains (averageDiagonal Y))
    (ht : T.Contains t) (h0 : 0≤t) (h1 : t≤1) (r : Fin 7) (j : Fin 3) :
    (transverseCoupledDiagonalPathBlocks B D M T r j).Contains
      (blockRows (orbitAverage Y+t • (Y-orbitAverage Y)) r j) := by
  have hJ := diagAverage_contains hY
  have h : (⟨max D.lo (diagAverageRange B).lo,min D.hi (diagAverageRange B).hi⟩ : RatInterval).Contains
      (averageDiagonal Y) := by
    unfold RatInterval.Contains
    push_cast
    exact ⟨max_le hD.1 hJ.1,le_min hD.2 hJ.2⟩
  exact coupledPathBlocksFrom_contains hY hM h ht h0 h1 r j

def transverseDiagMeanBoxAdmissible (B : Box) (D : RatInterval) : Prop :=
  D.lo≤(diagAverageRange B).hi ∧ (diagAverageRange B).lo≤D.hi

instance (B : Box) (D : RatInterval) : Decidable (transverseDiagMeanBoxAdmissible B D) := by
  unfold transverseDiagMeanBoxAdmissible
  infer_instance

theorem transverseDiagMeanBoxAdmissible_of_contains {B : Box} {D : RatInterval} {Y : Triple}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hD : D.Contains (averageDiagonal Y)) :
    transverseDiagMeanBoxAdmissible B D := by
  have hJ := diagAverage_contains hY
  exact ⟨by exact_mod_cast hD.1.trans hJ.2,by exact_mod_cast hJ.1.trans hD.2⟩

private def diagonalPositions : Finset Entry :=
  Finset.univ.map ⟨fun i => (i,i),fun _ _ h => congrArg Prod.fst h⟩

private theorem diagonalSum_eq (Y : Triple) :
    entriesSum Y diagonalPositions=3*averageDiagonal Y := by
  simp only [entriesSum,diagonalPositions,Finset.sum_map,Fin.sum_univ_three,averageDiagonal]
  change Y 0 0+Y 1 1+Y 2 2=3*((Y 0 0+Y 1 1+Y 2 2)/3)
  ring

def transverseDiagMeanContractBox (B : Box) (D : RatInterval) : Box :=
  fun i j => if i=j then
    let other := entriesRange B (diagonalPositions.erase (i,j))
    ⟨max (B i j).lo (3*D.lo-other.hi),min (B i j).hi (3*D.hi-other.lo)⟩
  else B i j

theorem transverseDiagMeanContractBox_contains {B : Box} {D : RatInterval} {Y : Triple}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hD : D.Contains (averageDiagonal Y)) :
    ∀ i j,(transverseDiagMeanContractBox B D i j).Contains (Y i j) := by
  intro i j
  by_cases h : i=j
  · have hm : (i,j)∈diagonalPositions :=
      Finset.mem_map.mpr ⟨i,Finset.mem_univ _,Prod.ext rfl h⟩
    have hRest := entriesRange_contains hY (diagonalPositions.erase (i,j))
    have E : entriesSum Y (diagonalPositions.erase (i,j))+Y i j=entriesSum Y diagonalPositions :=
      Finset.sum_erase_add diagonalPositions (fun ij => Y ij.1 ij.2) hm
    rw [diagonalSum_eq] at E
    unfold transverseDiagMeanContractBox RatInterval.Contains
    rw [if_pos h]
    push_cast
    exact ⟨max_le (hY i j).1 (by linarith only [E,hRest.2,hD.1]),
      le_min (hY i j).2 (by linarith only [E,hRest.1,hD.2])⟩
  · simpa only [transverseDiagMeanContractBox,if_neg h] using hY i j

def transverseMeanContractBox (B : Box) (M : RatInterval) : Box :=
  fun i j => if i=j then B i j else offSubsetRange B {(i,j)} (M.scale 6)

theorem transverseMeanContractBox_contains {B : Box} {M : RatInterval} {Y : Triple}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y)) :
    ∀ i j,(transverseMeanContractBox B M i j).Contains (Y i j) := by
  intro i j
  by_cases h : i=j
  · simpa [transverseMeanContractBox,h] using hY i j
  have H := RatInterval.contains_scale hM (6:ℚ)
  have T : (M.scale 6).Contains (entriesSum Y offPositions) := by
    rw [offSum_eq]
    simpa only [Rat.cast_ofNat] using H
  have ss : ({(i,j)}:Finset Entry)⊆offPositions := by
    rw [Finset.singleton_subset_iff]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  simpa only [transverseMeanContractBox,if_neg h,entriesSum,Finset.sum_singleton] using
    offSubsetRange_contains hY ss T

def transverseMeanBoxAdmissible (B : Box) (M : RatInterval) : Prop :=
  6*M.lo≤(entriesRange B offPositions).hi ∧ (entriesRange B offPositions).lo≤6*M.hi

instance (B : Box) (M : RatInterval) : Decidable (transverseMeanBoxAdmissible B M) := by
  unfold transverseMeanBoxAdmissible
  infer_instance

theorem transverseMeanBoxAdmissible_of_contains {B : Box} {M : RatInterval} {Y : Triple}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y)) :
    transverseMeanBoxAdmissible B M := by
  have H := entriesRange_contains hY offPositions
  rw [offSum_eq] at H
  have L := (mul_le_mul_of_nonneg_left hM.1 (by norm_num : (0:ℝ)≤6)).trans H.2
  have U := H.1.trans (mul_le_mul_of_nonneg_left hM.2 (by norm_num : (0:ℝ)≤6))
  exact ⟨by exact_mod_cast L,by exact_mod_cast U⟩


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MiddlePrimal
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 30000000

namespace HlawkaSchatten.MiddlePrimal.Hlawka320StrongSlice2Repair0

def P : RatInterval := ⟨(16/5:ℚ),(13/4:ℚ)⟩
def K : RatInterval := ⟨(11629/10000:ℚ),(11993/10000:ℚ)⟩
def M : RatInterval := ⟨(41/50:ℚ),(41/50:ℚ)⟩
def D : RatInterval := ⟨(-121/200:ℚ),(-117/200:ℚ)⟩
def budget : ℝ := ((0:ℚ):ℝ)

def seedBox (i : Fin 104) : Fin 3 → Fin 3 → RatInterval :=
  seamTransverseGridCell ((21/40:ℚ)) ((18/25:ℚ)) ((18/25:ℚ)) ((91/100:ℚ)) (middleHessianRepresentative i)

abbrev SeedSlack (i : Fin 104) := SeamIntegratedDiagSlackOn ((21/40:ℚ)) ((18/25:ℚ)) ((18/25:ℚ)) ((91/100:ℚ)) P M D K budget (seedBox i)

end HlawkaSchatten.MiddlePrimal.Hlawka320StrongSlice2Repair0
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MiddlePrimal
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 30000000

namespace HlawkaSchatten.MiddlePrimal.Hlawka320StrongSlice2Repair0

local instance : DecidableEq RatInterval :=
  fun x y => decidable_of_iff (x.lo=y.lo ∧ x.hi=y.hi) (by cases x; cases y; simp)
open scoped BigOperators

theorem transverse_round_of_weighted_steps {n : ℕ} (c : TransverseTaylorCell n)
    (K : RatInterval) (a b : Fin 7) (r : Fin n → ℤ)
    (hStep : ∀ i : Fin n,
      (r i : ℚ) ≤ 1000 * transverseScale *
          (TransverseTaylorCell.weightNumerator i * (c.path i).matrix K a b) ∧
      1000 * transverseScale *
          (TransverseTaylorCell.weightNumerator i * (c.path i).matrix K a b) ≤ (r i : ℚ) + 1)
    (hLower : 1000 * ((c.rounded a b : ℚ) - 1) ≤ ∑ i : Fin n, (r i : ℚ))
    (hUpper : (∑ i : Fin n, (r i : ℚ)) + n ≤ 1000 * ((c.rounded a b : ℚ) + 1)) :
    |transverseScale * c.matrix K a b - (c.rounded a b : ℚ)| ≤ 1 := by
  have hMatrix : 1000 * (transverseScale * c.matrix K a b) =
      ∑ i : Fin n, 1000 * transverseScale *
        (TransverseTaylorCell.weightNumerator i * (c.path i).matrix K a b) := by
    rw [← Finset.mul_sum, TransverseTaylorCell.matrix, mul_assoc]
  have hlo : (∑ i : Fin n, (r i : ℚ)) ≤ 1000 * (transverseScale * c.matrix K a b) := by
    rw [hMatrix]
    exact Finset.sum_le_sum fun i _ ↦ (hStep i).1
  have hup : 1000 * (transverseScale * c.matrix K a b) ≤ (∑ i : Fin n, (r i : ℚ)) + n := by
    rw [hMatrix]
    calc
      _ ≤ ∑ i : Fin n, ((r i : ℚ) + 1) := Finset.sum_le_sum fun i _ ↦ (hStep i).2
      _ = _ := by simp [Finset.sum_add_distrib]
  apply abs_le.mpr
  constructor
  · linarith only [hLower, hlo]
  · linarith only [hUpper, hup]


private def path95_0 : TransverseBlockModel where
  bounds := ![![⟨(-97/160:ℚ),(-813/1400:ℚ)⟩,⟨(569/700:ℚ),(41/50:ℚ)⟩,⟨(569/700:ℚ),(41/50:ℚ)⟩],![⟨(459/560:ℚ),(1157/1400:ℚ)⟩,⟨(-97/160:ℚ),(-813/1400:ℚ)⟩,⟨(569/700:ℚ),(41/50:ℚ)⟩],![⟨(239/1120:ℚ),(43/175:ℚ)⟩,⟨(1157/5600:ℚ),(669/2800:ℚ)⟩,⟨(569/350:ℚ),(41/25:ℚ)⟩],![⟨(459/560:ℚ),(1157/1400:ℚ)⟩,⟨(459/560:ℚ),(1157/1400:ℚ)⟩,⟨(-97/160:ℚ),(-813/1400:ℚ)⟩],![⟨(239/1120:ℚ),(43/175:ℚ)⟩,⟨(653/400:ℚ),(4609/2800:ℚ)⟩,⟨(1157/5600:ℚ),(669/2800:ℚ)⟩],![⟨(459/280:ℚ),(1157/700:ℚ)⟩,⟨(239/1120:ℚ),(43/175:ℚ)⟩,⟨(1157/5600:ℚ),(669/2800:ℚ)⟩],![⟨(1157/1120:ℚ),(1501/1400:ℚ)⟩,⟨(821/800:ℚ),(2983/2800:ℚ)⟩,⟨(5709/5600:ℚ),(741/700:ℚ)⟩]]
  powers := ![⟨![⟨(1709535631848,1756628933401),(1966156995092,2015977149270)⟩,⟨(5099718871692,5152826556616),(5246806165951,5299126995064)⟩,⟨(5099718871692,5152826556616),(5246806165951,5299126995064)⟩],![⟨(5069360043246,5209007849785),(5349518447698,5485069085055)⟩,⟨(7718231186367,7798607654232),(7803102566852,7880914626804)⟩,⟨(7718231186367,7798607654232),(7803102566852,7880914626804)⟩],⟨(13428822155177,13440106270492),(14797984702562,14814516487485)⟩⟩,⟨![⟨(5239382922783,5291744989967),(5381672936959,5433216794684)⟩,⟨(1709535631848,1756628933401),(1966156995092,2015977149270)⟩,⟨(5099718871692,5152826556616),(5246806165951,5299126995064)⟩],![⟨(7798854593365,7876795861295),(7879645042457,7955113638885)⟩,⟨(5069360043246,5209007849785),(5349518447698,5485069085055)⟩,⟨(7718231186367,7798607654232),(7803102566852,7880914626804)⟩],⟨(13695653703317,13707930408308),(15064402737668,15081998848152)⟩⟩,⟨![⟨(66044187910,71346982567),(104447685906,112041084022)⟩,⟨(59459647309,64337630510),(95361106328,102437241876)⟩,⟨(47352347113346,48516975733852),(48696787697183,49916313788727)⟩],![⟨(1450356774500,1566808265450),(1729967756035,1855737262368)⟩,⟨(1392937610715,1507212191367),(1670456258755,1794410094478)⟩,⟨(17916495567362,18357150884131),(18105587335359,18559010183198)⟩],⟨(138541106335300,139582512771446),(151854077103051,153035555409244)⟩⟩,⟨![⟨(5239382922783,5291744989967),(5381672936959,5433216794684)⟩,⟨(5239382922783,5291744989967),(5381672936959,5433216794684)⟩,⟨(1709535631848,1756628933401),(1966156995092,2015977149270)⟩],![⟨(7798854593365,7876795861295),(7879645042457,7955113638885)⟩,⟨(7798854593365,7876795861295),(7879645042457,7955113638885)⟩,⟨(5069360043246,5209007849785),(5349518447698,5485069085055)⟩],⟨(13964620235550,13977912517761),(15332754323415,15351436108640)⟩⟩,⟨![⟨(66044187910,71346982567),(104447685906,112041084022)⟩,⟨(47987730129701,49178227007067),(49276036211831,50519401812526)⟩,⟨(59459647309,64337630510),(95361106328,102437241876)⟩],![⟨(1450356774500,1566808265450),(1729967756035,1855737262368)⟩,⟨(18006272899380,18452978996998),(18186051312943,18644933811484)⟩,⟨(1392937610715,1507212191367),(1670456258755,1794410094478)⟩],⟨(141684201500321,142758358289409),(154949617147246,156164157903919)⟩⟩,⟨![⟨(48628950120293,49845691599992),(49929017555149,51199389978008)⟩,⟨(66044187910,71346982567),(104447685906,112041084022)⟩,⟨(59459647309,64337630510),(95361106328,102437241876)⟩],![⟨(18096124897028,18548906742609),(18276051901597,18741059896377)⟩,⟨(1450356774500,1566808265450),(1729967756035,1855737262368)⟩,⟨(1392937610715,1507212191367),(1670456258755,1794410094478)⟩],⟨(144885233742330,145992950874369),(158470334197365,159722694842508)⟩⟩,⟨![⟨(11096067145161,11114113892145),(12497078591214,12540681377997)⟩,⟨(10864510010370,10878594855687),(12245730868486,12284556202112)⟩,⟨(10636296888773,10646553774364),(11997880651348,12032075430143)⟩],![⟨(10397726832717,10414637792511),(10871843394112,10909775672925)⟩,⟨(10315821154257,10329194674567),(10789324780183,10823532549298)⟩,⟨(10234023719372,10243892681429),(10706911219220,10737426647016)⟩],⟨(73448752349248,73867196262944),(90366756507154,90935271151858)⟩⟩]
  eps := ![![(53/3125:ℚ),(53/3125:ℚ),(1/100:ℚ)],![(1671/100000:ℚ),(1/100:ℚ),(53/3125:ℚ)],![(8751/100000:ℚ),(1319/100000:ℚ),(1321/100000:ℚ)],![(1/100:ℚ),(1671/100000:ℚ),(1671/100000:ℚ)],![(1293/100000:ℚ),(8751/100000:ℚ),(259/20000:ℚ)],![(161/12500:ℚ),(1289/100000:ℚ),(8751/100000:ℚ)],![(269/12500:ℚ),(2159/100000:ℚ),(1083/50000:ℚ)]]

private def path95_1 : TransverseBlockModel where
  bounds := ![![⟨(-243/400:ℚ),(-807/1400:ℚ)⟩,⟨(141/175:ℚ),(459/560:ℚ)⟩,⟨(141/175:ℚ),(459/560:ℚ)⟩],![⟨(1147/1400:ℚ),(583/700:ℚ)⟩,⟨(-243/400:ℚ),(-807/1400:ℚ)⟩,⟨(141/175:ℚ),(459/560:ℚ)⟩],![⟨(593/2800:ℚ),(359/1400:ℚ)⟩,⟨(111/560:ℚ),(17/70:ℚ)⟩,⟨(282/175:ℚ),(459/280:ℚ)⟩],![⟨(1147/1400:ℚ),(583/700:ℚ)⟩,⟨(1147/1400:ℚ),(583/700:ℚ)⟩,⟨(-243/400:ℚ),(-807/1400:ℚ)⟩],![⟨(593/2800:ℚ),(359/1400:ℚ)⟩,⟨(13/8:ℚ),(2313/1400:ℚ)⟩,⟨(111/560:ℚ),(17/70:ℚ)⟩],![⟨(1147/700:ℚ),(583/350:ℚ)⟩,⟨(593/2800:ℚ),(359/1400:ℚ)⟩,⟨(111/560:ℚ),(17/70:ℚ)⟩],![⟨(2887/2800:ℚ),(61/56:ℚ)⟩,⟨(407/400:ℚ),(753/700:ℚ)⟩,⟨(2811/2800:ℚ),(1487/1400:ℚ)⟩]]
  powers := ![⟨![⟨(1668871399292,1715479754152),(1979362861398,2029308634564)⟩,⟨(4955511152894,5009327255040),(5239382922783,5291744989967)⟩,⟨(4955511152894,5009327255040),(5239382922783,5291744989967)⟩],![⟨(5022637950482,5162910527517),(5363309418006,5498643186678)⟩,⟨(7633546051879,7716445208269),(7798854593365,7876795861295)⟩,⟨(7633546051879,7716445208269),(7798854593365,7876795861295)⟩],⟨(12808594204785,12817630232911),(14795148933918,14811669463458)⟩⟩,⟨![⟨(5231966953738,5284370057911),(5518920942461,5569621048126)⟩,⟨(1668871399292,1715479754152),(1979362861398,2029308634564)⟩,⟨(4955511152894,5009327255040),(5239382922783,5291744989967)⟩],![⟨(7794607082596,7872677454703),(7956336515175,8029428176792)⟩,⟨(5022637950482,5162910527517),(5363309418006,5498643186678)⟩,⟨(7633546051879,7716445208269),(7798854593365,7876795861295)⟩],⟨(13328838348482,13339754421811),(15349355902853,15368105297107)⟩⟩,⟨![⟨(64441279009,69641692702),(119988836446,128437700431)⟩,⟨(51962327200,56341946345),(100551919243,107925189621)⟩,⟨(46033647820036,47145032971993),(48628950120293,49845691599992)⟩],![⟨(1436715666583,1552658676047),(1824769511699,1953258376652)⟩,⟨(1322570068199,1434042234672),(1704859530438,1829873457221)⟩,⟨(17727735834321,18155734555196),(18096124897028,18548906742609)⟩],⟨(132065861722678,133040449938295),(151605028075255,152783854218616)⟩⟩,⟨![⟨(5231966953738,5284370057911),(5518920942461,5569621048126)⟩,⟨(5231966953738,5284370057911),(5518920942461,5569621048126)⟩,⟨(1668871399292,1715479754152),(1979362861398,2029308634564)⟩],![⟨(7794607082596,7872677454703),(7956336515175,8029428176792)⟩,⟨(7794607082596,7872677454703),(7956336515175,8029428176792)⟩,⟨(5022637950482,5162910527517),(5363309418006,5498643186678)⟩],⟨(13857489980728,13870375963832),(15911837805082,15932907875960)⟩⟩,⟨![⟨(64441279009,69641692702),(119988836446,128437700431)⟩,⟨(47285803049297,48447730458830),(49860004193649,51127515676331)⟩,⟨(51962327200,56341946345),(100551919243,107925189621)⟩],![⟨(1436715666583,1552658676047),(1824769511699,1953258376652)⟩,⟨(17907049675473,18347069522871),(18266574669787,18730936707411)⟩,⟨(1322570068199,1434042234672),(1704859530438,1829873457221)⟩],⟨(138168826434830,139206367303882),(158210409744491,159459970493005)⟩⟩,⟨![⟨(48561177541728,49775138614768),(51182516287499,52505120415314)⟩,⟨(64441279009,69641692702),(119988836446,128437700431)⟩,⟨(51962327200,56341946345),(100551919243,107925189621)⟩],![⟨(18086663283275,18538804402552),(18446781876490,18923463986408)⟩,⟨(1436715666583,1552658676047),(1824769511699,1953258376652)⟩,⟨(1322570068199,1434042234672),(1704859530438,1829873457221)⟩],⟨(144499940970007,145603607737485),(165436781826167,166764635897079)⟩⟩,⟨![⟨(11028691995970,11045577972314),(13147821085785,13204162973716)⟩,⟨(10570855525842,10580029001423),(12630780728032,12676957741242)⟩,⟨(10126258404889,10128243789038),(12127893793576,12164507534800)⟩],![⟨(10374006196021,10389889786141),(11080775846552,11128259899375)⟩,⟨(10210365798373,10219226437996),(10915316259064,10955221686444)⟩,⟨(10047161358181,10049131234330),(10750273649553,10782728397607)⟩],⟨(70167155200981,70557714872942),(95337614843033,95952039278839)⟩⟩]
  eps := ![![(1161/50000:ℚ),(1161/50000:ℚ),(553/50000:ℚ)],![(1141/50000:ℚ),(1083/100000:ℚ),(1161/50000:ℚ)],![(12023/100000:ℚ),(517/25000:ℚ),(1037/50000:ℚ)],![(53/5000:ℚ),(1141/50000:ℚ),(1141/50000:ℚ)],![(2031/100000:ℚ),(12023/100000:ℚ),(2037/100000:ℚ)],![(403/20000:ℚ),(2021/100000:ℚ),(12023/100000:ℚ)],![(3191/100000:ℚ),(3211/100000:ℚ),(101/3125:ℚ)]]

private def path95_2 : TransverseBlockModel where
  bounds := ![![⟨(-487/800:ℚ),(-801/1400:ℚ)⟩,⟨(559/700:ℚ),(1147/1400:ℚ)⟩,⟨(559/700:ℚ),(1147/1400:ℚ)⟩],![⟨(2293/2800:ℚ),(47/56:ℚ)⟩,⟨(-487/800:ℚ),(-801/1400:ℚ)⟩,⟨(559/700:ℚ),(1147/1400:ℚ)⟩],![⟨(1177/5600:ℚ),(187/700:ℚ)⟩,⟨(1063/5600:ℚ),(691/2800:ℚ)⟩,⟨(559/350:ℚ),(1147/700:ℚ)⟩],![⟨(2293/2800:ℚ),(47/56:ℚ)⟩,⟨(2293/2800:ℚ),(47/56:ℚ)⟩,⟨(-487/800:ℚ),(-801/1400:ℚ)⟩],![⟨(1177/5600:ℚ),(187/700:ℚ)⟩,⟨(647/400:ℚ),(4643/2800:ℚ)⟩,⟨(1063/5600:ℚ),(691/2800:ℚ)⟩],![⟨(2293/1400:ℚ),(47/28:ℚ)⟩,⟨(1177/5600:ℚ),(187/700:ℚ)⟩,⟨(1063/5600:ℚ),(691/2800:ℚ)⟩],![⟨(5763/5600:ℚ),(1549/1400:ℚ)⟩,⟨(807/800:ℚ),(3041/2800:ℚ)⟩,⟨(1107/1120:ℚ),(373/350:ℚ)⟩]]
  powers := ![⟨![⟨(1628881764360,1674998171581),(1992630007711,2042700604939)⟩,⟨(4814151414696,4868599578957),(5231966953738,5284370057911)⟩,⟨(4814151414696,4868599578957),(5231966953738,5284370057911)⟩],![⟨(4976002621796,5116881701083),(5377107484264,5512222875504)⟩,⟨(7549048400387,7634428313045),(7794607082596,7872677454703)⟩,⟨(7549048400387,7634428313045),(7794607082596,7872677454703)⟩],⟨(12212027304574,12218982005951),(14792461106538,14808970969322)⟩⟩,⟨![⟨(5224558254854,5277002195198),(5658573358618,5708361376354)⟩,⟨(1628881764360,1674998171581),(1992630007711,2042700604939)⟩,⟨(4814151414696,4868599578957),(5231966953738,5284370057911)⟩],![⟨(7790360034695,7868559407155),(8033176121606,8103857526593)⟩,⟨(4976002621796,5116881701083),(5377107484264,5512222875504)⟩,⟨(7549048400387,7634428313045),(7794607082596,7872677454703)⟩],⟨(12972712603088,12982335308288),(15641347427036,15661294287708)⟩⟩,⟨![⟨(62865506138,67964635908),(137061850555,146412923629)⟩,⟨(45146285317,49057426299),(105935141762,113611959760)⟩,⟨(44740418619879,45800184920473),(48561177541728,49775138614768)⟩],![⟨(1423100413349,1538530545466),(1920566981397,2051598060491)⟩,⟨(1252943671526,1361489464490),(1739402220041,1865451744693)⟩,⟨(17539310489069,17954764138486),(18086663283275,18538804402552)⟩],⟨(125841382731888,126752601557757),(151365572552994,152541849807088)⟩⟩,⟨![⟨(5224558254854,5277002195198),(5658573358618,5708361376354)⟩,⟨(5224558254854,5277002195198),(5658573358618,5708361376354)⟩,⟨(1628881764360,1674998171581),(1992630007711,2042700604939)⟩],![⟨(7790360034695,7868559407155),(8033176121606,8103857526593)⟩,⟨(7790360034695,7868559407155),(8033176121606,8103857526593)⟩,⟨(4976002621796,5116881701083),(5377107484264,5512222875504)⟩],⟨(13752020162527,13764508457489),(16509432341497,16533030246713)⟩⟩,⟨![⟨(62865506138,67964635908),(137061850555,146412923629)⟩,⟨(46590967163586,47724780580486),(50448712539269,51740678562661)⟩,⟨(45146285317,49057426299),(105935141762,113611959760)⟩],![⟨(1423100413349,1538530545466),(1920566981397,2051598060491)⟩,⟨(17807918000266,18241282181888),(18347157231259,18817018652406)⟩,⟨(1252943671526,1361489464490),(1739402220041,1865451744693)⟩],⟨(134727487972206,135729433447699),(161534598464305,162820059263068)⟩⟩,⟨![⟨(48493469927506,49704654795365),(52457482581954,53833725590686)⟩,⟨(62865506138,67964635908),(137061850555,146412923629)⟩,⟨(45146285317,49057426299),(105935141762,113611959760)⟩],![⟨(18077202494386,18528703163389),(18617775619850,19106220399774)⟩,⟨(1423100413349,1538530545466),(1920566981397,2051598060491)⟩,⟨(1252943671526,1361489464490),(1739402220041,1865451744693)⟩],⟨(144118936237213,145218600626295),(172657608059810,174064603712839)⟩⟩,⟨![⟨(10961598638683,10977335199971),(13821488688452,13891559127098)⟩,⟨(10282704436619,10287184527823),(13024073671490,13077952739800)⟩,⟨(9627669962019,9633291770274),(12258872266718,12297945362986)⟩],![⟨(10350294595607,10365153563777),(11290366982995,11347605460326)⟩,⟨(10105091661463,10109494368216),(11041550588140,11087228190509)⟩,⟨(9855121837266,9860876459675),(10793665250760,10828068245770)⟩],⟨(67010043802176,67374193070540),(100561169444272,101224640261785)⟩⟩]
  eps := ![![(369/12500:ℚ),(369/12500:ℚ),(1653/100000:ℚ)],![(2891/100000:ℚ),(809/50000:ℚ),(369/12500:ℚ)],![(763/5000:ℚ),(2823/100000:ℚ),(1417/50000:ℚ)],![(317/20000:ℚ),(2891/100000:ℚ),(2891/100000:ℚ)],![(2769/100000:ℚ),(763/5000:ℚ),(139/5000:ℚ)],![(2737/100000:ℚ),(2747/100000:ℚ),(763/5000:ℚ)],![(4221/100000:ℚ),(2131/50000:ℚ),(269/6250:ℚ)]]

private def path95_3 : TransverseBlockModel where
  bounds := ![![⟨(-61/100:ℚ),(-159/280:ℚ)⟩,⟨(277/350:ℚ),(2293/2800:ℚ)⟩,⟨(277/350:ℚ),(2293/2800:ℚ)⟩],![⟨(573/700:ℚ),(148/175:ℚ)⟩,⟨(-61/100:ℚ),(-159/280:ℚ)⟩,⟨(277/350:ℚ),(2293/2800:ℚ)⟩],![⟨(73/350:ℚ),(389/1400:ℚ)⟩,⟨(127/700:ℚ),(351/1400:ℚ)⟩,⟨(277/175:ℚ),(2293/1400:ℚ)⟩],![⟨(573/700:ℚ),(148/175:ℚ)⟩,⟨(573/700:ℚ),(148/175:ℚ)⟩,⟨(-61/100:ℚ),(-159/280:ℚ)⟩],![⟨(73/350:ℚ),(389/1400:ℚ)⟩,⟨(161/100:ℚ),(233/140:ℚ)⟩,⟨(127/700:ℚ),(351/1400:ℚ)⟩],![⟨(573/350:ℚ),(296/175:ℚ)⟩,⟨(73/350:ℚ),(389/1400:ℚ)⟩,⟨(127/700:ℚ),(351/1400:ℚ)⟩],![⟨(719/700:ℚ),(1573/1400:ℚ)⟩,⟨(1:ℚ),(307/280:ℚ)⟩,⟨(681/700:ℚ),(1497/1400:ℚ)⟩]]
  powers := ![⟨![⟨(1589560463409,1635178233885),(2005958591684,2056153209771)⟩,⟨(4675608132184,4730614069267),(5224558254854,5277002195198)⟩,⟨(4675608132184,4730614069267),(5224558254854,5277002195198)⟩],![⟨(4929454544179,5070921780644),(5390912635541,5525808142353)⟩,⟨(7464739488233,7552558009164),(7790360034695,7868559407155)⟩,⟨(7464739488233,7552558009164),(7790360034695,7868559407155)⟩],⟨(11638412936608,11643444935160),(14789921468631,14806421254039)⟩⟩,⟨![⟨(5217156822170,5269641398131),(5800653406358,5849459433734)⟩,⟨(1589560463409,1635178233885),(2005958591684,2056153209771)⟩,⟨(4675608132184,4730614069267),(5224558254854,5277002195198)⟩],![⟨(7786113449813,7864441718776),(8110163009940,8178400984207)⟩,⟨(4929454544179,5070921780644),(5390912635541,5525808142353)⟩,⟨(7464739488233,7552558009164),(7790360034695,7868559407155)⟩],⟨(12627005611199,12635399521092),(15940525636972,15961715609467)⟩⟩,⟨![⟨(61316612140,66315555283),(155747142847,166046226359)⟩,⟨(38975658648,42448092500),(111514672315,119501417969)⟩,⟨(43472388795929,44482131662078),(48493469927506,49704654795365)⟩],![⟨(1409511162935,1524424004878),(2017330046604,2150729929496)⟩,⟨(1184082877928,1289575629270),(1774082659565,1901143490849)⟩,⟨(17351221922288,17754242622101),(18077202494386,18528703163389)⟩],⟨(119859952998115,120711111431283),(151136117349731,152309953186482)⟩⟩,⟨![⟨(5217156822170,5269641398131),(5800653406358,5849459433734)⟩,⟨(5217156822170,5269641398131),(5800653406358,5849459433734)⟩,⟨(1589560463409,1635178233885),(2005958591684,2056153209771)⟩],![⟨(7786113449813,7864441718776),(8110163009940,8178400984207)⟩,⟨(7786113449813,7864441718776),(8110163009940,8178400984207)⟩,⟨(4929454544179,5070921780644),(5390912635541,5525808142353)⟩],⟨(13648186848867,13660285885916),(17126006081053,17152276963693)⟩⟩,⟨![⟨(61316612140,66315555283),(155747142847,166046226359)⟩,⟨(45903183216435,47009333858740),(51042182160683,52358913675346)⟩,⟨(38975658648,42448092500),(111514672315,119501417969)⟩],![⟨(1409511162935,1524424004878),(2017330046604,2150729929496)⟩,⟨(17708878213199,18135617398535),(18427798823875,18903179429292)⟩,⟨(1184082877928,1289575629270),(1774082659565,1901143490849)⟩],⟨(131358811475179,132326158173454),(164923543705142,166245806687616)⟩⟩,⟨![⟨(48425827243644,49634240104095),(53754115433198,55185426420061)⟩,⟨(61316612140,66315555283),(155747142847,166046226359)⟩,⟨(38975658648,42448092500),(111514672315,119501417969)⟩],![⟨(18067742530651,18518603025477),(18789031514125,19289327110510)⟩,⟨(1409511162935,1524424004878),(2017330046604,2150729929496)⟩,⟨(1184082877928,1289575629270),(1774082659565,1901143490849)⟩],⟨(143742026527923,144837734409212),(180140359114763,181630284651863)⟩⟩,⟨![⟨(10894786429214,10909384877192),(14518515020479,14603341205481)⟩,⟨(9999999999999,10000000000002),(13425705028849,13487644745501)⟩,⟨(9144489880942,9157080457493),(12390819967161,12432393143623)⟩],![⟨(10326592045270,10340429142283),(11500608625667,11567802326507)⟩,⟨(9999999999999,10000000000002),(11168025912866,11219549788828)⟩,⟨(9661873339202,9675176274356),(10837085944606,10873446095710)⟩],⟨(63988359091112,64327630911556),(106048196821425,106764027929746)⟩⟩]
  eps := ![![(3587/100000:ℚ),(3587/100000:ℚ),(441/20000:ℚ)],![(3499/100000:ℚ),(1077/50000:ℚ),(3587/100000:ℚ)],![(923/5000:ℚ),(3583/100000:ℚ),(1801/50000:ℚ)],![(421/20000:ℚ),(3499/100000:ℚ),(3499/100000:ℚ)],![(1753/50000:ℚ),(923/5000:ℚ),(141/4000:ℚ)],![(3451/100000:ℚ),(347/10000:ℚ),(923/5000:ℚ)],![(5243/100000:ℚ),(5311/100000:ℚ),(5381/100000:ℚ)]]

private def path95_4 : TransverseBlockModel where
  bounds := ![![⟨(-489/800:ℚ),(-789/1400:ℚ)⟩,⟨(549/700:ℚ),(573/700:ℚ)⟩,⟨(549/700:ℚ),(573/700:ℚ)⟩],![⟨(2291/2800:ℚ),(1193/1400:ℚ)⟩,⟨(-489/800:ℚ),(-789/1400:ℚ)⟩,⟨(549/700:ℚ),(573/700:ℚ)⟩],![⟨(1159/5600:ℚ),(101/350:ℚ)⟩,⟨(969/5600:ℚ),(713/2800:ℚ)⟩,⟨(549/350:ℚ),(573/350:ℚ)⟩],![⟨(2291/2800:ℚ),(1193/1400:ℚ)⟩,⟨(2291/2800:ℚ),(1193/1400:ℚ)⟩,⟨(-489/800:ℚ),(-789/1400:ℚ)⟩],![⟨(1159/5600:ℚ),(101/350:ℚ)⟩,⟨(641/400:ℚ),(4677/2800:ℚ)⟩,⟨(969/5600:ℚ),(713/2800:ℚ)⟩],![⟨(2291/1400:ℚ),(1193/700:ℚ)⟩,⟨(1159/5600:ℚ),(101/350:ℚ)⟩,⟨(969/5600:ℚ),(713/2800:ℚ)⟩],![⟨(5741/5600:ℚ),(1597/1400:ℚ)⟩,⟨(793/800:ℚ),(3099/2800:ℚ)⟩,⟨(5361/5600:ℚ),(751/700:ℚ)⟩]]
  powers := ![⟨![⟨(1550901244517,1596013998168),(2019348771052,2069666598497)⟩,⟨(4539849850860,4595341319527),(5217156822170,5269641398131)⟩,⟨(4539849850860,4595341319527),(5217156822170,5269641398131)⟩],![⟨(4882994211048,5025031181931),(5404724860945,5539398978079)⟩,⟨(7380620591577,7470835354123),(7786113449813,7864441718776)⟩,⟨(7380620591577,7470835354123),(7786113449813,7864441718776)⟩],⟨(11087057865259,11090317919796),(14787530270259,14804020568443)⟩⟩,⟨![⟨(5209762651726,5262287663011),(5945184351116,5992936907831)⟩,⟨(1550901244517,1596013998168),(2019348771052,2069666598497)⟩,⟨(4539849850860,4595341319527),(5217156822170,5269641398131)⟩],![⟨(7781867328103,7860324389690),(8187296339704,8253057855195)⟩,⟨(4882994211048,5025031181931),(5404724860945,5539398978079)⟩,⟨(7380620591577,7470835354123),(7786113449813,7864441718776)⟩],⟨(12291452075253,12298679155760),(16247041494995,16269521726491)⟩⟩,⟨![⟨(59794340347,64694194320),(176125938645,187417721705)⟩,⟨(33414978623,36478283997),(117294424878,125597442252)⟩,⟨(42229288115109,43190573949513),(48425827243644,49634240104095)⟩],![⟨(1395948065471,1510339187273),(2115030632702,2250629439144)⟩,⟨(1116014115249,1218324281958),(1808899226843,1936947271067)⟩,⟨(17163472563464,17554173041283),(18067742530651,18518603025477)⟩],⟨(114114031151436,114908302583067),(150917072307036,152088578426973)⟩⟩,⟨![⟨(5209762651726,5262287663011),(5945184351116,5992936907831)⟩,⟨(5209762651726,5262287663011),(5945184351116,5992936907831)⟩,⟨(1550901244517,1596013998168),(2019348771052,2069666598497)⟩],![⟨(7781867328103,7860324389690),(8187296339704,8253057855195)⟩,⟨(7781867328103,7860324389690),(8187296339704,8253057855195)⟩,⟨(4882994211048,5025031181931),(5404724860945,5539398978079)⟩],⟨(13545966400798,13557684432912),(17762035659770,17791130412436)⟩⟩,⟨![⟨(59794340347,64694194320),(176125938645,187417721705)⟩,⟨(45222411988100,46301346830710),(51640433985203,52982244239461)⟩,⟨(33414978623,36478283997),(117294424878,125597442252)⟩],![⟨(1395948065471,1510339187273),(2115030632702,2250629439144)⟩,⟨(17609930656554,18030075600756),(18508499275291,18989418822282)⟩,⟨(1116014115249,1218324281958),(1808899226843,1936947271067)⟩],⟨(128061444658218,128995165766812),(168378633027669,169738622940634)⟩⟩,⟨![⟨(48358249456163,49563894503277),(55072614140998,56560444242814)⟩,⟨(59794340347,64694194320),(176125938645,187417721705)⟩,⟨(33414978623,36478283997),(117294424878,125597442252)⟩],![⟨(18058283392356,18508503989179),(18960547963911,19472782119629)⟩,⟨(1395948065471,1510339187273),(2115030632702,2250629439144)⟩,⟨(1116014115249,1218324281958),(1808899226843,1936947271067)⟩],⟨(143369021677748,144460816842591),(187892751805999,189469539804091)⟩⟩,⟨![⟨(10828254723726,10841726306384),(15239335049001,15339982405689)⟩,⟨(9718414116152,9722685571634),(13835770312093,13906137553225)⟩,⟨(8678362476407,8697308932670),(12523740793907,12567855109179)⟩],![⟨(10302898558854,10315716538583),(11711492821755,11788840736976)⟩,⟨(9890744891600,9895092090225),(11294740410261,11352184246351)⟩,⟨(9469394835921,9490068260843),(10880535653331,10918861852192)⟩],⟨(61088792038140,61404577031477),(111809822215547,112581512582892)⟩⟩]
  eps := ![![(4227/100000:ℚ),(4227/100000:ℚ),(2761/100000:ℚ)],![(821/20000:ℚ),(269/10000:ℚ),(4227/100000:ℚ)],![(21623/100000:ℚ),(1087/25000:ℚ),(2189/50000:ℚ)],![(1311/50000:ℚ),(821/20000:ℚ),(821/20000:ℚ)],![(2121/50000:ℚ),(21623/100000:ℚ),(4271/100000:ℚ)],![(26/625:ℚ),(4187/100000:ℚ),(21623/100000:ℚ)],![(6257/100000:ℚ),(3179/50000:ℚ),(6463/100000:ℚ)]]

private def path95_5 : TransverseBlockModel where
  bounds := ![![⟨(-49/80:ℚ),(-783/1400:ℚ)⟩,⟨(136/175:ℚ),(2291/2800:ℚ)⟩,⟨(136/175:ℚ),(2291/2800:ℚ)⟩],![⟨(229/280:ℚ),(601/700:ℚ)⟩,⟨(-49/80:ℚ),(-783/1400:ℚ)⟩,⟨(136/175:ℚ),(2291/2800:ℚ)⟩],![⟨(23/112:ℚ),(419/1400:ℚ)⟩,⟨(461/2800:ℚ),(181/700:ℚ)⟩,⟨(272/175:ℚ),(2291/1400:ℚ)⟩],![⟨(229/280:ℚ),(601/700:ℚ)⟩,⟨(229/280:ℚ),(601/700:ℚ)⟩,⟨(-49/80:ℚ),(-783/1400:ℚ)⟩],![⟨(23/112:ℚ),(419/1400:ℚ)⟩,⟨(319/200:ℚ),(2347/1400:ℚ)⟩,⟨(461/2800:ℚ),(181/700:ℚ)⟩],![⟨(229/140:ℚ),(601/350:ℚ)⟩,⟨(23/112:ℚ),(419/1400:ℚ)⟩,⟨(461/2800:ℚ),(181/700:ℚ)⟩],![⟨(573/560:ℚ),(1621/1400:ℚ)⟩,⟨(393/400:ℚ),(391/350:ℚ)⟩,⟨(2637/2800:ℚ),(1507/1400:ℚ)⟩]]
  powers := ![⟨![⟨(1512897867544,1557499530500),(2032800703631,2083240920617)⟩,⟨(4406845187121,4462751976325),(5209762651726,5262287663011)⟩,⟨(4406845187121,4462751976325),(5209762651726,5262287663011)⟩],![⟨(4836622122381,4979210326361),(5418544149624,5552995373570)⟩,⟨(7296693006899,7389261422736),(7781867328103,7860324389690)⟩,⟨(7296693006899,7389261422736),(7781867328103,7860324389690)⟩],⟨(10557283938231,10558915208212),(14785287763337,14801769165245)⟩⟩,⟨![⟨(5202375739560,5254940986142),(6092189502583,6138815519208)⟩,⟨(1512897867544,1557499530500),(2032800703631,2083240920617)⟩,⟨(4406845187121,4462751976325),(5209762651726,5262287663011)⟩],![⟨(7777621669715,7856207420024),(8264575281536,8327827454553)⟩,⟨(4836622122381,4979210326361),(5418544149624,5552995373570)⟩,⟨(7296693006899,7389261422736),(7781867328103,7860324389690)⟩],⟨(11965792182337,11971911874474),(16561048629259,16584867808450)⟩⟩,⟨![⟨(58298434588,63100296904),(198280250399,210608143239)⟩,⟨(28429184738,31112668450),(123278328788,131903922788)⟩,⟨(41010846831696,41925213209936),(48358249456163,49563894503277)⟩],![⟨(1382411273128,1496276227496),(2213642499096,2351273692594)⟩,⟨(1048766043622,1147761024247),(1843850343598,1972861700351)⟩,⟨(16976064881875,17354558479595),(18058283392356,18508503989179)⟩],⟨(108596248371039,109336674729606),(150708850298910,151878142662203)⟩⟩,⟨![⟨(5202375739560,5254940986142),(6092189502583,6138815519208)⟩,⟨(5202375739560,5254940986142),(6092189502583,6138815519208)⟩,⟨(1512897867544,1557499530500),(2032800703631,2083240920617)⟩],![⟨(7777621669715,7856207420024),(8264575281536,8327827454553)⟩,⟨(7777621669715,7856207420024),(8264575281536,8327827454553)⟩,⟨(4836622122381,4979210326361),(5418544149624,5552995373570)⟩],⟨(13445335468883,13456680575214),(18418006291517,18450081714095)⟩⟩,⟨![⟨(58298434588,63100296904),(198280250399,210608143239)⟩,⟨(44548614295360,45600776084102),(52243488955416,53610693501278)⟩,⟨(28429184738,31112668450),(123278328788,131903922788)⟩],![⟨(1382411273128,1496276227496),(2213642499096,2351273692594)⟩,⟨(17511075675497,17924657219997),(18589258414292,19075736616963)⟩,⟨(1048766043622,1147761024247),(1843850343598,1972861700351)⟩],⟨(124834057361712,125735103113346),(171901281479357,173299946231022)⟩⟩,⟨![⟨(48290736531088,49493617955233),(56413178308344,57959000819351)⟩,⟨(58298434588,63100296904),(198280250399,210608143239)⟩,⟨(28429184738,31112668450),(123278328788,131903922788)⟩],![⟨(18048825079790,18498406054854),(19132323395483,19656583454561)⟩,⟨(1382411273128,1496276227496),(2213642499096,2351273692594)⟩,⟨(1048766043622,1147761024247),(1843850343598,1972861700351)⟩],⟨(142999734414333,144087658611335),(195922675997364,197590407521229)⟩⟩,⟨![⟨(10762002878625,10774358790289),(15984385070566,16101957733053)⟩,⟨(9442365708432,9450704606215),(14254365213830,14333535203270)⟩,⟨(8228948038043,8253662668157),(12657638648560,12704335495659)⟩],![⟨(10279214150248,10291015769654),(11923011833926,12010711188014)⟩,⟨(9781730625314,9790369228641),(11421692288081,11485129364673)⟩,⟨(9277695681041,9305560095302),(10924014299637,10964315420535)⟩],⟨(58322205942083,58615949609767),(117857526682979,118688768305584)⟩⟩]
  eps := ![![(609/12500:ℚ),(609/12500:ℚ),(831/25000:ℚ)],![(471/10000:ℚ),(1613/50000:ℚ),(609/12500:ℚ)],![(24749/100000:ℚ),(2559/50000:ℚ),(5161/100000:ℚ)],![(627/20000:ℚ),(471/10000:ℚ),(471/10000:ℚ)],![(2489/50000:ℚ),(24749/100000:ℚ),(2509/50000:ℚ)],![(4863/100000:ℚ),(4901/100000:ℚ),(24749/100000:ℚ)],![(7263/100000:ℚ),(7403/100000:ℚ),(7551/100000:ℚ)]]

private def path95_6 : TransverseBlockModel where
  bounds := ![![⟨(-491/800:ℚ),(-111/200:ℚ)⟩,⟨(77/100:ℚ),(229/280:ℚ)⟩,⟨(77/100:ℚ),(229/280:ℚ)⟩],![⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(-491/800:ℚ),(-111/200:ℚ)⟩,⟨(77/100:ℚ),(229/280:ℚ)⟩],![⟨(163/800:ℚ),(31/100:ℚ)⟩,⟨(5/32:ℚ),(21/80:ℚ)⟩,⟨(77/50:ℚ),(229/140:ℚ)⟩],![⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(-491/800:ℚ),(-111/200:ℚ)⟩],![⟨(163/800:ℚ),(31/100:ℚ)⟩,⟨(127/80:ℚ),(673/400:ℚ)⟩,⟨(5/32:ℚ),(21/80:ℚ)⟩],![⟨(327/200:ℚ),(173/100:ℚ)⟩,⟨(163/800:ℚ),(31/100:ℚ)⟩,⟨(5/32:ℚ),(21/80:ℚ)⟩],![⟨(817/800:ℚ),(47/40:ℚ)⟩,⟨(779/800:ℚ),(451/400:ℚ)⟩,⟨(741/800:ℚ),(27/25:ℚ)⟩]]
  powers := ![⟨![⟨(1475544104204,1519628905969),(2046314547317,2096876325691)⟩,⟨(4276562828739,4332816739669),(5202375739560,5254940986142)⟩,⟨(4276562828739,4332816739669),(5202375739560,5254940986142)⟩],![⟨(4790338784856,4933459641157),(5432370490763,5566597319745)⟩,⟨(7212958051509,7307837307587),(7777621669715,7856207420024)⟩,⟨(7212958051509,7307837307587),(7777621669715,7856207420024)⟩],⟨(10048427888436,10048566194128),(14783194201661,14799667299054)⟩⟩,⟨![⟨(5194996081713,5247601363827),(6241692214455,6287117021225)⟩,⟨(1475544104204,1519628905969),(2046314547317,2096876325691)⟩,⟨(4276562828739,4332816739669),(5202375739560,5254940986142)⟩],![⟨(7773376474802,7852090809903),(8341999016948,8402709106518)⟩,⟨(4790338784856,4933459641157),(5432370490763,5566597319745)⟩,⟨(7212958051509,7307837307587),(7777621669715,7856207420024)⟩],⟨(11649771530695,11654840830759),(16882703363997,16907911761588)⟩⟩,⟨![⟨(56828639185,61533607320),(222292855641,235698826507)⟩,⟨(23983639328,26316254836),(129470328570,138424761776)⟩,⟨(39816795690874,40685751549556),(48290736531088,49493617955233)⟩],![⟨(1368900940157,1482235262293),(2313141057669,2452641274773)⟩,⟨(982369866938,1077913798018),(1878934473599,2008885431647)⟩,⟨(16789001387617,17155402070146),(18048825079790,18498406054854)⟩],⟨(103299405951743,103988901762330),(150511867249703,151679066108185)⟩⟩,⟨![⟨(5194996081713,5247601363827),(6241692214455,6287117021225)⟩,⟨(5194996081713,5247601363827),(6241692214455,6287117021225)⟩,⟨(1475544104204,1519628905969),(2046314547317,2096876325691)⟩],![⟨(7773376474802,7852090809903),(8341999016948,8402709106518)⟩,⟨(7773376474802,7852090809903),(8341999016948,8402709106518)⟩,⟨(4790338784856,4933459641157),(5432370490763,5566597319745)⟩],⟨(13346270989647,13357251078891),(19094411858491,19129630818595)⟩⟩,⟨![⟨(56828639185,61533607320),(222292855641,235698826507)⟩,⟨(43881750991654,44907578257384),(52851368029140,54244284728198)⟩,⟨(23983639328,26316254836),(129470328570,138424761776)⟩],![⟨(1368900940157,1482235262293),(2313141057669,2452641274773)⟩,⟨(17412313618114,17819362691256),(18670076070779,19162132600280)⟩,⟨(982369866938,1077913798018),(1878934473599,2008885431647)⟩],⟨(121675341330190,122544639469511),(175492931926985,176931243145106)⟩⟩,⟨![⟨(48223288434447,49423410422288),(57776007839621,59381318328716)⟩,⟨(56828639185,61533607320),(222292855641,235698826507)⟩,⟨(23983639328,26316254836),(129470328570,138424761776)⟩],![⟨(18039367593242,18488309222864),(19304356256346,19840729168605)⟩,⟨(1368900940157,1482235262293),(2313141057669,2452641274773)⟩,⟨(982369866938,1077913798018),(1878934473599,2008885431647)⟩],⟨(142633980404122,143718073375942),(204238197066664,206001105966195)⟩⟩,⟨![⟨(10696030250565,10707281631984),(16754102695129,16889743980987)⟩,⟨(9171793743827,9184000658181),(14681585605934,14769941979620)⟩,⟨(7795908231018,7825828155575),(12792517435325,12841838542591)⟩],![⟨(10255538833392,10266326852532),(12135158131374,12233404422625)⟩,⟨(9672958808072,9685832732521),(11548879784020,11618382981102)⟩,⟨(9086785497680,9121659681482),(10967521806691,11009806706611)⟩],⟨(55683231111602,55956301173315),(124203154225962,125097840328418)⟩⟩]
  eps := ![![(5521/100000:ℚ),(5521/100000:ℚ),(3891/100000:ℚ)],![(5313/100000:ℚ),(3763/100000:ℚ),(5521/100000:ℚ)],![(13919/50000:ℚ),(2947/50000:ℚ),(186/3125:ℚ)],![(729/20000:ℚ),(5313/100000:ℚ),(5313/100000:ℚ)],![(357/6250:ℚ),(13919/50000:ℚ),(2883/50000:ℚ)],![(5559/100000:ℚ),(561/10000:ℚ),(13919/50000:ℚ)],![(4131/50000:ℚ),(4223/50000:ℚ),(2161/25000:ℚ)]]

private def path95_7 : TransverseBlockModel where
  bounds := ![![⟨(-123/200:ℚ),(-771/1400:ℚ)⟩,⟨(267/350:ℚ),(327/400:ℚ)⟩,⟨(267/350:ℚ),(327/400:ℚ)⟩],![⟨(143/175:ℚ),(61/70:ℚ)⟩,⟨(-123/200:ℚ),(-771/1400:ℚ)⟩,⟨(267/350:ℚ),(327/400:ℚ)⟩],![⟨(283/1400:ℚ),(449/1400:ℚ)⟩,⟨(207/1400:ℚ),(373/1400:ℚ)⟩,⟨(267/175:ℚ),(327/200:ℚ)⟩],![⟨(143/175:ℚ),(61/70:ℚ)⟩,⟨(143/175:ℚ),(61/70:ℚ)⟩,⟨(-123/200:ℚ),(-771/1400:ℚ)⟩],![⟨(283/1400:ℚ),(449/1400:ℚ)⟩,⟨(79/50:ℚ),(591/350:ℚ)⟩,⟨(207/1400:ℚ),(373/1400:ℚ)⟩],![⟨(286/175:ℚ),(61/35:ℚ)⟩,⟨(283/1400:ℚ),(449/1400:ℚ)⟩,⟨(207/1400:ℚ),(373/1400:ℚ)⟩],![⟨(1427/1400:ℚ),(1669/1400:ℚ)⟩,⟨(193/200:ℚ),(1593/1400:ℚ)⟩,⟨(51/56:ℚ),(1517/1400:ℚ)⟩]]
  powers := ![⟨![⟨(1438833738131,1482396208734),(2059890460087,2110572963341)⟩,⟨(4148971535354,4205506363380),(5194996081713,5247601363827)⟩,⟨(4148971535354,4205506363380),(5194996081713,5247601363827)⟩],![⟨(4744144711989,4887779559480),(5446203873588,5580204807561)⟩,⟨(7129417064077,7226564119484),(7773376474802,7852090809903)⟩,⟨(7129417064077,7226564119484),(7773376474802,7852090809903)⟩],⟨(9558615213828,9559841136735),(14781249840910,14797715226382)⟩⟩,⟨![⟨(5187623674225,5240268792368),(6393715884185,6437863199840)⟩,⟨(1438833738131,1482396208734),(2059890460087,2110572963341)⟩,⟨(4148971535354,4205506363380),(5194996081713,5247601363827)⟩],![⟨(7769131743515,7847974559453),(8419566738110,8477702144373)⟩,⟨(4744144711989,4887779559480),(5446203873588,5580204807561)⟩,⟨(7129417064077,7226564119484),(7773376474802,7852090809903)⟩],⟨(11343141056423,11347214594392),(17212164749805,17238814259738)⟩⟩,⟨![⟨(55384698962,59993870252),(248247276339,262771691714)⟩,⟨(20044143660,22054407324),(135874383761,145163873294)⟩,⟨(38646865932334,39471891758312),(48223288434447,49423410422288)⟩],![⟨(1355417222937,1468216430349),(2413503214902,2554712108360)⟩,⟨(916859706794,1008813236069),(1914150120932,2045017154245)⟩,⟨(16602284632660,16956706996849),(18039367593242,18488309222864)⟩],⟨(98216472883163,98857829243671),(150326542165105,151491772095458)⟩⟩,⟨![⟨(5187623674225,5240268792368),(6393715884185,6437863199840)⟩,⟨(5187623674225,5240268792368),(6393715884185,6437863199840)⟩,⟨(1438833738131,1482396208734),(2059890460087,2110572963341)⟩],![⟨(7769131743515,7847974559453),(8419566738110,8477702144373)⟩,⟨(7769131743515,7847974559453),(8419566738110,8477702144373)⟩,⟨(4744144711989,4887779559480),(5446203873588,5580204807561)⟩],⟨(13248750182004,13259372995709),(19791755001977,19830286598077)⟩⟩,⟨![⟨(55384698962,59993870252),(248247276339,262771691714)⟩,⟨(43221782967218,44221710039970),(53464092179377,54883041208699)⟩,⟨(20044143660,22054407324),(135874383761,145163873294)⟩],![⟨(1355417222937,1468216430349),(2413503214902,2554712108360)⟩,⟨(17313644835449,17714192453122),(18750952075759,19248606560523)⟩,⟨(916859706794,1008813236069),(1914150120932,2045017154245)⟩],⟨(118584009995177,119422466238330),(179155055396858,180634008997045)⟩⟩,⟨![⟨(48155905132269,49353271866773),(59161302938800,60827619366242)⟩,⟨(55384698962,59993870252),(248247276339,262771691714)⟩,⟨(20044143660,22054407324),(135874383761,145163873294)⟩],![⟨(18029910933000,18478213493569),(19476645014788,20025217340406)⟩,⟨(1355417222937,1468216430349),(2413503214902,2554712108360)⟩,⟨(916859706794,1008813236069),(1914150120932,2045017154245)⟩],⟨(142271578306393,143351877826903),(212847558385384,214710035678038)⟩⟩,⟨![⟨(10630336196449,10640494134877),(17548926830468,17703819711091)⟩,⟨(8906637325067,8922517382421),(15117527538217,15215462408252)⟩,⟨(7378906113023,7413492919248),(12928381060999,12980368493024)⟩],![⟨(10231872622272,10241649804310),(12347924381378,12456911420622)⟩,⟨(9564431072047,9581483940423),(11676301164938,11751942967753)⟩,⟨(8896674190866,8938375161385),(11011058098117,11055335616833)⟩],⟨(53166671792566,53420361607396),(130858918968991,131821152439135)⟩⟩]
  eps := ![![(193/3125:ℚ),(193/3125:ℚ),(279/6250:ℚ)],![(1183/20000:ℚ),(43/1000:ℚ),(193/3125:ℚ)],![(30889/100000:ℚ),(1669/25000:ℚ),(6751/100000:ℚ)],![(83/2000:ℚ),(1183/20000:ℚ),(1183/20000:ℚ)],![(3223/50000:ℚ),(30889/100000:ℚ),(1629/25000:ℚ)],![(1/16:ℚ),(3157/50000:ℚ),(30889/100000:ℚ)],![(2313/25000:ℚ),(593/6250:ℚ),(4871/50000:ℚ)]]

private def path95_8 : TransverseBlockModel where
  bounds := ![![⟨(-493/800:ℚ),(-153/280:ℚ)⟩,⟨(529/700:ℚ),(143/175:ℚ)⟩,⟨(529/700:ℚ),(143/175:ℚ)⟩],![⟨(2287/2800:ℚ),(1229/1400:ℚ)⟩,⟨(-493/800:ℚ),(-153/280:ℚ)⟩,⟨(529/700:ℚ),(143/175:ℚ)⟩],![⟨(1123/5600:ℚ),(58/175:ℚ)⟩,⟨(781/5600:ℚ),(757/2800:ℚ)⟩,⟨(529/350:ℚ),(286/175:ℚ)⟩],![⟨(2287/2800:ℚ),(1229/1400:ℚ)⟩,⟨(2287/2800:ℚ),(1229/1400:ℚ)⟩,⟨(-493/800:ℚ),(-153/280:ℚ)⟩],![⟨(1123/5600:ℚ),(58/175:ℚ)⟩,⟨(629/400:ℚ),(949/560:ℚ)⟩,⟨(781/5600:ℚ),(757/2800:ℚ)⟩],![⟨(2287/1400:ℚ),(1229/700:ℚ)⟩,⟨(1123/5600:ℚ),(58/175:ℚ)⟩,⟨(781/5600:ℚ),(757/2800:ℚ)⟩],![⟨(5697/5600:ℚ),(1693/1400:ℚ)⟩,⟨(153/160:ℚ),(643/560:ℚ)⟩,⟨(5013/5600:ℚ),(761/700:ℚ)⟩]]
  powers := ![⟨![⟨(1402760564949,1445795532088),(2073528599997,2124330983248)⟩,⟨(4024040138975,4080791655489),(5187623674225,5240268792368)⟩,⟨(4024040138975,4080791655489),(5187623674225,5240268792368)⟩],![⟨(4698040424284,4842170520551),(5460044287361,5593817828003)⟩,⟨(7046071405184,7145442987944),(7769131743515,7847974559453)⟩,⟨(7046071405184,7145442987944),(7769131743515,7847974559453)⟩],⟨(9088421344287,9090889595529),(14779454938648,14795913205644)⟩⟩,⟨![⟨(5180258513137,5232943268070),(6548283952736,6591075873421)⟩,⟨(1402760564949,1445795532088),(2073528599997,2124330983248)⟩,⟨(4024040138975,4080791655489),(5187623674225,5240268792368)⟩],![⟨(7764887476007,7843858668799),(8497277647629,8552805910263)⟩,⟨(4698040424284,4842170520551),(5460044287361,5593817828003)⟩,⟨(7046071405184,7145442987944),(7769131743515,7847974559453)⟩],⟨(11045656960389,11048787076558),(17549594593959,17577738775396)⟩⟩,⟨![⟨(53966359245,58480830785),(276227759500,291909227489)⟩,⟨(16576955525,18292860480),(142494468742,152125183152)⟩,⟨(37500789293949,38283337314621),(48155905132269,49353271866773)⟩],![⟨(1341960280021,1454219872331),(2514707233871,2657467328120)⟩,⟨(852273055679,940493088269),(1949495828358,2081255592279)⟩,⟨(16415917211947,16758476495729),(18029910933000,18478213493569)⟩],⟨(93340583441820,93936471916861),(150153297175527,151316687113820)⟩⟩,⟨![⟨(5180258513137,5232943268070),(6548283952736,6591075873421)⟩,⟨(5180258513137,5232943268070),(6548283952736,6591075873421)⟩,⟨(1402760564949,1445795532088),(2073528599997,2124330983248)⟩],![⟨(7764887476007,7843858668799),(8497277647629,8552805910263)⟩,⟨(7764887476007,7843858668799),(8497277647629,8552805910263)⟩,⟨(4698040424284,4842170520551),(5460044287361,5593817828003)⟩],⟨(13152750543734,13163023659558),(20510547213392,20552566940660)⟩⟩,⟨![⟨(53966359245,58480830785),(276227759500,291909227489)⟩,⟨(42568671149228,43543128172400),(54081682394272,55526986252281)⟩,⟨(16576955525,18292860480),(142494468742,152125183152)⟩],![⟨(1341960280021,1454219872331),(2514707233871,2657467328120)⟩,⟨(17215069681545,17609146947825),(18831886261333,19335158287317)⟩,⟨(852273055679,940493088269),(1949495828358,2081255592279)⟩],⟨(115558798263059,116367296750184),(182889151422169,184409768186543)⟩⟩,⟨![⟨(48088586590587,49283202251021),(60569264107655,62298126941228)⟩,⟨(53966359245,58480830785),(276227759500,291909227489)⟩,⟨(16576955525,18292860480),(142494468742,152125183152)⟩],![⟨(18020455099353,18468118867332),(19649188159451,20210046073434)⟩,⟨(1341960280021,1454219872331),(2514707233871,2657467328120)⟩,⟨(852273055679,940493088269),(1949495828358,2081255592279)⟩],⟨(141912349835318,142988891747219),(221759183812542,223725782151826)⟩⟩,⟨![⟨(10564920073423,10573995602715),(18369297667012,18544665233770)⟩,⟨(8646835691536,8666198534996),(15562287237117,15670201255468)⟩,⟨(6977606151757,7016345530043),(13065233434961,13119929593515)⟩],![⟨(10208215530925,10216984642137),(12561303441307,12681223389242)⟩,⟨(9456149075284,9477324212735),(11803954726120,11885807230674)⟩,⟨(8707371960734,8755714926634),(11054623097990,11100902058158)⟩],⟨(50767502392935,51003034271846),(137837412380551,138871514442011)⟩⟩]
  eps := ![![(1709/25000:ℚ),(1709/25000:ℚ),(2521/50000:ℚ)],![(3257/50000:ℚ),(2419/50000:ℚ),(1709/25000:ℚ)],![(16951/50000:ℚ),(3731/50000:ℚ),(3779/50000:ℚ)],![(1163/25000:ℚ),(3257/50000:ℚ),(3257/50000:ℚ)],![(7179/100000:ℚ),(16951/50000:ℚ),(7267/100000:ℚ)],![(3467/50000:ℚ),(1403/20000:ℚ),(16951/50000:ℚ)],![(2047/20000:ℚ),(10527/100000:ℚ),(5423/50000:ℚ)]]

private def path95_9 : TransverseBlockModel where
  bounds := ![![⟨(-247/400:ℚ),(-759/1400:ℚ)⟩,⟨(131/175:ℚ),(2287/2800:ℚ)⟩,⟨(131/175:ℚ),(2287/2800:ℚ)⟩],![⟨(1143/1400:ℚ),(619/700:ℚ)⟩,⟨(-247/400:ℚ),(-759/1400:ℚ)⟩,⟨(131/175:ℚ),(2287/2800:ℚ)⟩],![⟨(557/2800:ℚ),(479/1400:ℚ)⟩,⟨(367/2800:ℚ),(48/175:ℚ)⟩,⟨(262/175:ℚ),(2287/1400:ℚ)⟩],![⟨(1143/1400:ℚ),(619/700:ℚ)⟩,⟨(1143/1400:ℚ),(619/700:ℚ)⟩,⟨(-247/400:ℚ),(-759/1400:ℚ)⟩],![⟨(557/2800:ℚ),(479/1400:ℚ)⟩,⟨(313/200:ℚ),(2381/1400:ℚ)⟩,⟨(367/2800:ℚ),(48/175:ℚ)⟩],![⟨(1143/700:ℚ),(619/350:ℚ)⟩,⟨(557/2800:ℚ),(479/1400:ℚ)⟩,⟨(367/2800:ℚ),(48/175:ℚ)⟩],![⟨(2843/2800:ℚ),(1717/1400:ℚ)⟩,⟨(379/400:ℚ),(811/700:ℚ)⟩,⟨(2463/2800:ℚ),(1527/1400:ℚ)⟩]]
  powers := ![⟨![⟨(1367318392339,1409820978506),(2087229125186,2138150535157)⟩,⟨(3901737544485,3958643478645),(5180258513137,5232943268070)⟩,⟨(3901737544485,3958643478645),(5180258513137,5232943268070)⟩],![⟨(4652026449382,4796632969789),(5473891721384,5607436372093)⟩,⟨(6962922457891,7064475061679),(7764887476007,7843858668799)⟩,⟨(6962922457891,7064475061679),(7764887476007,7843858668799)⟩],⟨(8637358202170,8640953473228),(14777809754363,14794261497204)⟩⟩,⟨![⟨(5172900594490,5225624787238),(6705419904346,6746776892549)⟩,⟨(1367318392339,1409820978506),(2087229125186,2138150535157)⟩,⟨(3901737544485,3958643478645),(5180258513137,5232943268070)⟩],![⟨(7760643672429,7839743138067),(8575130958343,8628019755008)⟩,⟨(4652026449382,4796632969789),(5473891721384,5607436372093)⟩,⟨(6962922457891,7064475061679),(7764887476007,7843858668799)⟩],⟨(10757080635335,10759317455203),(17895157490759,17924851610825)⟩⟩,⟨![⟨(52573365868,56994234412),(306319258914,323194475628)⟩,⟨(13548808576,14997736026),(149334572569,159312628756)⟩,⟨(36378298015494,37119792390211),(48088586590587,49283202251021)⟩],![⟨(1328530272184,1440245730935),(2616732613063,2760889170758)⟩,⟨(788651331956,872990744859),(1984970175767,2117599503307)⟩,⟨(16229901764531,16560713856277),(18020455099353,18468118867332)⟩],⟨(88665034796599,89218011229865),(149992557591450,151154240869191)⟩⟩,⟨![⟨(5172900594490,5225624787238),(6705419904346,6746776892549)⟩,⟨(5172900594490,5225624787238),(6705419904346,6746776892549)⟩,⟨(1367318392339,1409820978506),(2087229125186,2138150535157)⟩],![⟨(7760643672429,7839743138067),(8575130958343,8628019755008)⟩,⟨(7760643672429,7839743138067),(8575130958343,8628019755008)⟩,⟨(4652026449382,4796632969789),(5473891721384,5607436372093)⟩],⟨(13058249847965,13068180682871),(21251308925582,21296998844464)⟩⟩,⟨![⟨(52573365868,56994234412),(306319258914,323194475628)⟩,⟨(41922376501932,42871789446518),(54704159677069,56176143189403)⟩,⟨(13548808576,14997736026),(149334572569,159312628756)⟩],![⟨(1328530272184,1440245730935),(2616732613063,2760889170758)⟩,⟨(17116588513481,17504226621286),(18912878460684,19421787571606)⟩,⟨(788651331956,872990744859),(1984970175767,2117599503307)⟩],⟨(112598462308640,113377866049388),(186696748397235,188260074563611)⟩⟩,⟨![⟨(48021332775439,49213201537371),(62000092144008,63793064474648)⟩,⟨(52573365868,56994234412),(306319258914,323194475628)⟩,⟨(13548808576,14997736026),(149334572569,159312628756)⟩],![⟨(18011000092590,18458025344513),(19821984198915,20395213495488)⟩,⟨(1328530272184,1440245730935),(2616732613063,2760889170758)⟩,⟨(788651331956,872990744859),(1984970175767,2117599503307)⟩],⟨(141556119831235,142628938084222),(230981680202561,233057118433378)⟩⟩,⟨![⟨(10499781238885,10507785339577),(19215656663062,19412762589329)⟩,⟨(8392328220197,8414987973877),(16015961104415,16134263526250)⟩,⟨(6591674242930,6634075619623),(13203078469171,13260526094122)⟩],![⟨(10184567573435,10192331383224),(12775288351064,12906331754261)⟩,⟨(9348114502347,9373354932229),(11931838790555,12019973709009)⟩,⟨(8518889316587,8573687630581),(11098216730836,11146505938074)⟩],⟨(48480863732195,48699392143553),(145151610539955,146262129665446)⟩⟩]
  eps := ![![(7501/100000:ℚ),(7501/100000:ℚ),(2813/50000:ℚ)],![(7113/100000:ℚ),(43/800:ℚ),(7501/100000:ℚ)],![(36877/100000:ℚ),(1651/20000:ℚ),(8373/100000:ℚ)],![(5151/100000:ℚ),(7113/100000:ℚ),(7113/100000:ℚ)],![(989/12500:ℚ),(36877/100000:ℚ),(8019/100000:ℚ)],![(7613/100000:ℚ),(7711/100000:ℚ),(36877/100000:ℚ)],![(11209/100000:ℚ),(2891/25000:ℚ),(2989/25000:ℚ)]]

private def path95_10 : TransverseBlockModel where
  bounds := ![![⟨(-99/160:ℚ),(-753/1400:ℚ)⟩,⟨(519/700:ℚ),(1143/1400:ℚ)⟩,⟨(519/700:ℚ),(1143/1400:ℚ)⟩],![⟨(457/560:ℚ),(1247/1400:ℚ)⟩,⟨(-99/160:ℚ),(-753/1400:ℚ)⟩,⟨(519/700:ℚ),(1143/1400:ℚ)⟩],![⟨(221/1120:ℚ),(247/700:ℚ)⟩,⟨(687/5600:ℚ),(779/2800:ℚ)⟩,⟨(519/350:ℚ),(1143/700:ℚ)⟩],![⟨(457/560:ℚ),(1247/1400:ℚ)⟩,⟨(457/560:ℚ),(1247/1400:ℚ)⟩,⟨(-99/160:ℚ),(-753/1400:ℚ)⟩],![⟨(221/1120:ℚ),(247/700:ℚ)⟩,⟨(623/400:ℚ),(4779/2800:ℚ)⟩,⟨(687/5600:ℚ),(779/2800:ℚ)⟩],![⟨(457/280:ℚ),(1247/700:ℚ)⟩,⟨(221/1120:ℚ),(247/700:ℚ)⟩,⟨(687/5600:ℚ),(779/2800:ℚ)⟩],![⟨(227/224:ℚ),(1741/1400:ℚ)⟩,⟨(751/800:ℚ),(3273/2800:ℚ)⟩,⟨(4839/5600:ℚ),(383/350:ℚ)⟩]]
  powers := ![⟨![⟨(1332501040115,1374466659709),(2100992193871,2152031768871)⟩,⟨(3782032730158,3839032750525),(5172900594490,5225624787238)⟩,⟨(3782032730158,3839032750525),(5172900594490,5225624787238)⟩],![⟨(4606103322218,4751167358944),(5487746164995,5621060430882)⟩,⟨(6879971628326,6983661509115),(7760643672429,7839743138067)⟩,⟨(6879971628326,6983661509115),(7760643672429,7839743138067)⟩],⟨(8204813743800,8209427079590),(14776314549454,14792760363355)⟩⟩,⟨![⟨(5165549914327,5218313346174),(6865147266286,6904988139833)⟩,⟨(1332501040115,1374466659709),(2100992193871,2152031768871)⟩,⟨(3782032730158,3839032750525),(5172900594490,5225624787238)⟩],![⟨(7756400332934,7835627967384),(8653125893111,8703343037932)⟩,⟨(4606103322218,4751167358944),(5487746164995,5621060430882)⟩,⟨(6879971628326,6983661509115),(7760643672429,7839743138067)⟩],⟨(10477178593216,10478570100646),(18249020851881,18280321929172)⟩⟩,⟨![⟨(51205465169,55533827031),(338607417935,356711016738)⟩,⟨(10926933691,12135561409),(156398698821,166730158973)⟩,⟨(35279124842445,35980961855028),(48021332775439,49213201537371)⟩],![⟨(1315127362469,1426294150930),(2719559979488,2864960877917)⟩,⟨(726040567489,806347886681),(2020571778712,2154047676969)⟩,⟨(16044240974749,16363422422849),(18011000092590,18458025344513)⟩],⟨(84183284628088,84695792873996),(149844751970397,151004866352282)⟩⟩,⟨![⟨(5165549914327,5218313346174),(6865147266286,6904988139833)⟩,⟨(5165549914327,5218313346174),(6865147266286,6904988139833)⟩,⟨(1332501040115,1374466659709),(2100992193871,2152031768871)⟩],![⟨(7756400332934,7835627967384),(8653125893111,8703343037932)⟩,⟨(7756400332934,7835627967384),(8653125893111,8703343037932)⟩,⟨(4606103322218,4751167358944),(5487746164995,5621060430882)⟩],⟨(12965226139697,12974821953102),(22014569604395,22064118511931)⟩⟩,⟨![⟨(51205465169,55533827031),(338607417935,356711016738)⟩,⟨(41282860026802,42207650705657),(55331545046065,56830535371432)⟩,⟨(10926933691,12135561409),(156398698821,166730158973)⟩],![⟨(1315127362469,1426294150930),(2719559979488,2864960877917)⟩,⟨(17018201691417,17399431923163),(18993928508068,19508494205641)⟩,⟨(726040567489,806347886681),(2020571778712,2154047676969)⟩],⟨(109701779375242,110452930687403),(190579403938448,192186511800207)⟩⟩,⟨![⟨(47954143652862,49143269688166),(63453988139987,65312655796884)⟩,⟨(51205465169,55533827031),(338607417935,356711016738)⟩,⟨(10926933691,12135561409),(156398698821,166730158973)⟩],![⟨(18001545913000,18447932925474),(19995031661291,20580717758209)⟩,⟨(1315127362469,1426294150930),(2719559979488,2864960877917)⟩,⟨(726040567489,806347886681),(2020571778712,2154047676969)⟩],⟨(141202716342333,142271843031928),(240523839926912,242713007728599)⟩⟩,⟨![⟨(10434919050479,10441862649879),(20088446530391,20308595529555)⟩,⟨(8143054426541,8168829659683),(16478645715964,16607754462646)⟩,⟨(6220777728815,6266373895157),(13341920078159,13402162248396)⟩],![⟨(10160928763936,10167690044836),(12989872325934,13132228151583)⟩,⟨(9240329064995,9269577504645),(12059951708243,12154440374177)⟩,⟨(8331237091876,8392302201230),(11141838921626,11192147164603)⟩],⟨(46302059315504,46504673985421),(152814881449199,154006602517662)⟩⟩]
  eps := ![![(8171/100000:ℚ),(8171/100000:ℚ),(1243/20000:ℚ)],![(7709/100000:ℚ),(5913/100000:ℚ),(8171/100000:ℚ)],![(19907/50000:ℚ),(2263/25000:ℚ),(2299/25000:ℚ)],![(2823/50000:ℚ),(7709/100000:ℚ),(7709/100000:ℚ)],![(8643/100000:ℚ),(19907/50000:ℚ),(2193/25000:ℚ)],![(4143/50000:ℚ),(8403/100000:ℚ),(19907/50000:ℚ)],![(12177/100000:ℚ),(63/500:ℚ),(1307/10000:ℚ)]]

private def path95_11 : TransverseBlockModel where
  bounds := ![![⟨(-31/50:ℚ),(-747/1400:ℚ)⟩,⟨(257/350:ℚ),(457/560:ℚ)⟩,⟨(257/350:ℚ),(457/560:ℚ)⟩],![⟨(571/700:ℚ),(157/175:ℚ)⟩,⟨(-31/50:ℚ),(-747/1400:ℚ)⟩,⟨(257/350:ℚ),(457/560:ℚ)⟩],![⟨(137/700:ℚ),(509/1400:ℚ)⟩,⟨(4/35:ℚ),(79/280:ℚ)⟩,⟨(257/175:ℚ),(457/280:ℚ)⟩],![⟨(571/700:ℚ),(157/175:ℚ)⟩,⟨(571/700:ℚ),(157/175:ℚ)⟩,⟨(-31/50:ℚ),(-747/1400:ℚ)⟩],![⟨(137/700:ℚ),(509/1400:ℚ)⟩,⟨(31/20:ℚ),(1199/700:ℚ)⟩,⟨(4/35:ℚ),(79/280:ℚ)⟩],![⟨(571/350:ℚ),(314/175:ℚ)⟩,⟨(137/700:ℚ),(509/1400:ℚ)⟩,⟨(4/35:ℚ),(79/280:ℚ)⟩],![⟨(177/175:ℚ),(353/280:ℚ)⟩,⟨(93/100:ℚ),(1651/1400:ℚ)⟩,⟨(297/350:ℚ),(1537/1400:ℚ)⟩]]
  powers := ![⟨![⟨(1298302340291,1339726696721),(2114817964349,2165974834255)⟩,⟨(3664894748184,3721930444256),(5165549914327,5218313346174)⟩,⟨(3664894748184,3721930444256),(5165549914327,5218313346174)⟩],![⟨(4560271585177,4705774146242),(5501607607571,5634689995458)⟩,⟨(6797220346298,6903003518923),(7756400332934,7835627967384)⟩,⟨(6797220346298,6903003518923),(7756400332934,7835627967384)⟩],⟨(7790190066035,7795718631919),(14774969587243,14791410068330)⟩⟩,⟨![⟨(5158206468688,5211008941185),(7027489608625,7065731529722)⟩,⟨(1298302340291,1339726696721),(2114817964349,2165974834255)⟩,⟨(3664894748184,3721930444256),(5165549914327,5218313346174)⟩],![⟨(7752157457674,7831513156875),(8731261684618,8778775126687)⟩,⟨(4560271585177,4705774146242),(5501607607571,5634689995458)⟩,⟨(6797220346298,6903003518923),(7756400332934,7835627967384)⟩],⟨(10205722392707,10206314501379),(18611354936771,18644321785622)⟩⟩,⟨![⟨(49862404003,54099354951),(373178553214,392542956682)⟩,⟨(8679082719,9673290501),(163690865436,174381733998)⟩,⟨(34203003029831,34866551282229),(47954143652862,49143269688166)⟩],![⟨(1301751716245,1412365279206),(2823170994023,2969666610423)⟩,⟨(664492270819,740611303905),(2056299287020,2190598933714)⟩,⟨(15858937573446,16166605596123),(18001545913000,18447932925474)⟩],⟨(79888948762452,80363324337857),(149710312195002,150868999918527)⟩⟩,⟨![⟨(5158206468688,5211008941185),(7027489608625,7065731529722)⟩,⟨(5158206468688,5211008941185),(7027489608625,7065731529722)⟩,⟨(1298302340291,1339726696721),(2114817964349,2165974834255)⟩],![⟨(7752157457674,7831513156875),(8731261684618,8778775126687)⟩,⟨(7752157457674,7831513156875),(8731261684618,8778775126687)⟩,⟨(4560271585177,4705774146242),(5501607607571,5634689995458)⟩],⟨(12873657732320,12882925629178),(22800867840519,22854471444429)⟩⟩,⟨![⟨(49862404003,54099354951),(373178553214,392542956682)⟩,⟨(40650082762667,41550668844828),(55963859534573,57490186170584)⟩,⟨(8679082719,9673290501),(163690865436,174381733998)⟩],![⟨(1301751716245,1412365279206),(2823170994023,2969666610423)⟩,⟨(16919909578632,17294763306901),(19075036238803,19595277982964)⟩,⟨(664492270819,740611303905),(2056299287020,2190598933714)⟩],⟨(106867547582298,107591268523654),(194538705251476,196190693768293)⟩⟩,⟨![⟨(47887019188900,49073406665752),(64931153480319,66857125145494)⟩,⟨(49862404003,54099354951),(373178553214,392542956682)⟩,⟨(8679082719,9673290501),(163690865436,174381733998)⟩],![⟨(17992092560874,18437841610579),(20168329093824,20766557036602)⟩,⟨(1301751716245,1412365279206),(2823170994023,2969666610423)⟩,⟨(664492270819,740611303905),(2056299287020,2190598933714)⟩],⟨(140851970718660,141917436125846),(250394643409265,252702606027147)⟩⟩,⟨![⟨(10370332866097,10376226838374),(20988111220208,21232649499732)⟩,⟨(7898953965539,7927667656446),(16950437820446,17090779542174)⟩,⟨(5864585417369,5912932154492),(13481762179017,13544842313369)⟩],![⟨(10137299116609,10143060644298),(13205048749803,13358904419256)⟩,⟨(9132794502878,9165993359286),(12188291855521,12289205229091)⟩,⟨(8144426460200,8211567855040),(11185489595772,11237825646291)⟩],⟨(44226551632742,44414280542011),(160840992389354,162118946089984)⟩⟩]
  eps := ![![(8847/100000:ℚ),(8847/100000:ℚ),(681/10000:ℚ)],![(519/6250:ℚ),(1613/25000:ℚ),(8847/100000:ℚ)],![(42713/100000:ℚ),(308/3125:ℚ),(2507/25000:ℚ)],![(6137/100000:ℚ),(519/6250:ℚ),(519/6250:ℚ)],![(4687/50000:ℚ),(42713/100000:ℚ),(9527/100000:ℚ)],![(8953/100000:ℚ),(909/10000:ℚ),(42713/100000:ℚ)],![(13137/100000:ℚ),(13633/100000:ℚ),(14191/100000:ℚ)]]

private def path95_12 : TransverseBlockModel where
  bounds := ![![⟨(-497/800:ℚ),(-741/1400:ℚ)⟩,⟨(509/700:ℚ),(571/700:ℚ)⟩,⟨(509/700:ℚ),(571/700:ℚ)⟩],![⟨(2283/2800:ℚ),(253/280:ℚ)⟩,⟨(-497/800:ℚ),(-741/1400:ℚ)⟩,⟨(509/700:ℚ),(571/700:ℚ)⟩],![⟨(1087/5600:ℚ),(131/350:ℚ)⟩,⟨(593/5600:ℚ),(801/2800:ℚ)⟩,⟨(509/350:ℚ),(571/350:ℚ)⟩],![⟨(2283/2800:ℚ),(253/280:ℚ)⟩,⟨(2283/2800:ℚ),(253/280:ℚ)⟩,⟨(-497/800:ℚ),(-741/1400:ℚ)⟩],![⟨(1087/5600:ℚ),(131/350:ℚ)⟩,⟨(617/400:ℚ),(4813/2800:ℚ)⟩,⟨(593/5600:ℚ),(801/2800:ℚ)⟩],![⟨(2283/1400:ℚ),(253/140:ℚ)⟩,⟨(1087/5600:ℚ),(131/350:ℚ)⟩,⟨(593/5600:ℚ),(801/2800:ℚ)⟩],![⟨(5653/5600:ℚ),(1789/1400:ℚ)⟩,⟨(737/800:ℚ),(3331/2800:ℚ)⟩,⟨(933/1120:ℚ),(771/700:ℚ)⟩]]
  powers := ![⟨![⟨(1264716137157,1305595219925),(2128706595000,2179979881234)⟩,⟨(3550292725204,3607307588842),(5158206468688,5211008941185)⟩,⟨(3550292725204,3607307588842),(5158206468688,5211008941185)⟩],![⟨(4514531788260,4660453796529),(5515476038527,5648325056937)⟩,⟨(6714670065926,6822502300564),(7752157457674,7831513156875)⟩,⟨(6714670065926,6822502300564),(7752157457674,7831513156875)⟩],⟨(7392903208083,7399250062168),(14773775133009,14790210878345)⟩⟩,⟨![⟨(5150870253618,5203711568575),(7192470544001,7229029008319)⟩,⟨(1264716137157,1305595219925),(2128706595000,2179979881234)⟩,⟨(3550292725204,3607307588842),(5158206468688,5211008941185)⟩],![⟨(7747915046801,7827398706666),(8809537575180,8854315397087)⟩,⟨(4514531788260,4660453796529),(5515476038527,5648325056937)⟩,⟨(6714670065926,6822502300564),(7752157457674,7831513156875)⟩],⟨(9942325190128,9942488566956),(18982332883062,19017026158607)⟩⟩,⟨![⟨(48543929736,52690564896),(410119639301,430774913779)⟩,⟨(6773555063,7578326853),(171215104564,182271325225)⟩,⟨(33149666346158,33776266953254),(47887019188900,49073406665752)⟩],![⟨(1288403501252,1398459264823),(2927548267264,3074991372169)⟩,⟨(604064526883,675833942521),(2092151383480,2227252123600)⟩,⟨(15673994339238,15970266834595),(17992092560874,18437841610579)⟩],⟨(75775798820564,76214272477349),(149589673562035,150747081379124)⟩⟩,⟨![⟨(5150870253618,5203711568575),(7192470544001,7229029008319)⟩,⟨(5150870253618,5203711568575),(7192470544001,7229029008319)⟩,⟨(1264716137157,1305595219925),(2128706595000,2179979881234)⟩],![⟨(7747915046801,7827398706666),(8809537575180,8854315397087)⟩,⟨(7747915046801,7827398706666),(8809537575180,8854315397087)⟩,⟨(4514531788260,4660453796529),(5515476038527,5648325056937)⟩],⟨(12783523204199,12792470138043),(23610751441577,23668612537131)⟩⟩,⟨![⟨(48543929736,52690564896),(410119639301,430774913779)⟩,⟨(40024005785862,40900800810899),(56601124190872,58155118979870)⟩,⟨(6773555063,7578326853),(171215104564,182271325225)⟩],![⟨(1288403501252,1398459264823),(2927548267264,3074991372169)⟩,⟨(16821712541570,17190221229781),(19156201489258,19682138698403)⟩,⟨(604064526883,675833942521),(2092151383480,2227252123600)⟩],⟨(104094585741750,104791678535263),(198576269504687,200274264924279)⟩⟩,⟨![⟨(47819959349596,49003612432479),(66431789840637,68426697163005)⟩,⟨(48543929736,52690564896),(410119639301,430774913779)⟩,⟨(6773555063,7578326853),(171215104564,182271325225)⟩],![⟨(17982640036501,18427751400190),(20341875062513,20952729528582)⟩,⟨(1288403501252,1398459264823),(2927548267264,3074991372169)⟩,⟨(604064526883,675833942521),(2092151383480,2227252123600)⟩],⟨(140503717720283,141565550352084),(260603261674064,263035264740344)⟩⟩,⟨![⟨(10306022043882,10310877210152),(21915095909463,22185411621107)⟩,⟨(7659966632622,7691446132377),(17431434338143,17583444476261)⟩,⟨(5522767601959,5573443301814),(13622608691399,13688570549550)⟩],![⟨(10113678645687,10118443198995),(13420811168727,13586352589898)⟩,⟨(9025512584257,9062603949638),(12316857634422,12424266307390)⟩,⟨(7958468952391,8031494111695),(11229168679121,11283541292205)⟩],⟨(42249958482779,42423770762185),(169244117321554,170613589807808)⟩⟩]
  eps := ![![(1191/12500:ℚ),(1191/12500:ℚ),(7411/100000:ℚ)],![(4449/50000:ℚ),(699/10000:ℚ),(1191/12500:ℚ)],![(45573/100000:ℚ),(1333/12500:ℚ),(2717/25000:ℚ)],![(53/800:ℚ),(4449/50000:ℚ),(4449/50000:ℚ)],![(1263/12500:ℚ),(45573/100000:ℚ),(10283/100000:ℚ)],![(4807/50000:ℚ),(4887/50000:ℚ),(45573/100000:ℚ)],![(14089/100000:ℚ),(2933/20000:ℚ),(15317/100000:ℚ)]]

private def path95_13 : TransverseBlockModel where
  bounds := ![![⟨(-249/400:ℚ),(-21/40:ℚ)⟩,⟨(18/25:ℚ),(2283/2800:ℚ)⟩,⟨(18/25:ℚ),(2283/2800:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-249/400:ℚ),(-21/40:ℚ)⟩,⟨(18/25:ℚ),(2283/2800:ℚ)⟩],![⟨(77/400:ℚ),(77/200:ℚ)⟩,⟨(39/400:ℚ),(29/100:ℚ)⟩,⟨(36/25:ℚ),(2283/1400:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-249/400:ℚ),(-21/40:ℚ)⟩],![⟨(77/400:ℚ),(77/200:ℚ)⟩,⟨(307/200:ℚ),(69/40:ℚ)⟩,⟨(39/400:ℚ),(29/100:ℚ)⟩],![⟨(163/100:ℚ),(91/50:ℚ)⟩,⟨(77/400:ℚ),(77/200:ℚ)⟩,⟨(39/400:ℚ),(29/100:ℚ)⟩],![⟨(403/400:ℚ),(259/200:ℚ)⟩,⟨(73/80:ℚ),(6/5:ℚ)⟩,⟨(327/400:ℚ),(221/200:ℚ)⟩]]
  powers := ![⟨![⟨(1231736287351,1272066369130),(2142658244280,2194047059793)⟩,⟨(3438195862848,3495135269596),(5150870253618,5203711568575)⟩,⟨(3438195862848,3495135269596),(5150870253618,5203711568575)⟩],![⟨(4468884489258,4615206781419),(5529351447313,5661965606470)⟩,⟨(6632322266298,6742159084868),(7747915046801,7827398706666)⟩,⟨(6632322266298,6742159084868),(7747915046801,7827398706666)⟩],⟨(7012382954232,7019456824890),(14772731453971,14789163061572)⟩⟩,⟨![⟨(5143541265158,5196421224650),(7360113727389,7394902553203)⟩,⟨(1231736287351,1272066369130),(2142658244280,2194047059793)⟩,⟨(3438195862848,3495135269596),(5150870253618,5203711568575)⟩],![⟨(7743673100468,7823284616883),(8887952816555,8929963232947)⟩,⟨(4468884489258,4615206781419),(5529351447313,5661965606470)⟩,⟨(6632322266298,6742159084868),(7747915046801,7827398706666)⟩],⟨(9686381670099,9687258551480),(19362130737019,19398612981020)⟩⟩,⟨![⟨(47249790254,51307204001),(449518294035,471492006674)⟩,⟨(5179227653,5818549996),(178975462415,190402915127)⟩,⟨(32118849077404,32709815862992),(47819959349596,49003612432479)⟩],![⟨(1275082887658,1384576259060),(3032675284444,3180920942299)⟩,⟨(544823421954,612076265026),(2128126782594,2264006125151)⟩,⟨(15489414099828,15774409656150),(17982640036501,18427751400190)⟩],⟨(71837759883496,72242461102848),(149483274882000,150639554102823)⟩⟩,⟨![⟨(5143541265158,5196421224650),(7360113727389,7394902553203)⟩,⟨(5143541265158,5196421224650),(7360113727389,7394902553203)⟩,⟨(1231736287351,1272066369130),(2142658244280,2194047059793)⟩],![⟨(7743673100468,7823284616883),(8887952816555,8929963232947)⟩,⟨(7743673100468,7823284616883),(8887952816555,8929963232947)⟩,⟨(4468884489258,4615206781419),(5529351447313,5661965606470)⟩],⟨(12694801395227,12703434171147),(24444777524509,24507106174204)⟩⟩,⟨![⟨(47249790254,51307204001),(449518294035,471492006674)⟩,⟨(39404590210373,40258003602790),(57243360078169,58825357213041)⟩,⟨(5179227653,5818549996),(178975462415,190402915127)⟩],![⟨(1275082887658,1384576259060),(3032675284444,3180920942299)⟩,⟨(16723610949876,17085806152974),(19237424096842,19769076148051)⟩,⟨(544823421954,612076265026),(2128126782594,2264006125151)⟩],⟨(101381733184925,102052980637387),(202693744208472,204438900699534)⟩⟩,⟨![⟨(47752964101000,48933886950702),(67956099185810,70021596894738)⟩,⟨(47249790254,51307204001),(449518294035,471492006674)⟩,⟨(5179227653,5818549996),(178975462415,190402915127)⟩],![⟨(17973188340170,18417662294669),(20515668151735,21139233454517)⟩,⟨(1275082887658,1384576259060),(3032675284444,3180920942299)⟩,⟨(544823421954,612076265026),(2128126782594,2264006125151)⟩],⟨(140157795642533,141216022273721),(271159058908283,273720533353091)⟩⟩,⟨![⟨(10241985942223,10245813070638),(22869846987498,23167370673764)⟩,⟨(7426032364666,7460109360649),(17921732359736,18085855208697)⟩,⟨(5194996081713,5247601363827),(13764463537507,13833351220913)⟩],![⟨(10090067365452,10093837726370),(13637153284833,13814564883508)⟩,⟨(8918485106749,8959410754016),(12445647472038,12559621672707)⟩,⟨(7773376474802,7852090809903),(11272876097956,11329294011927)⟩],⟨(40368049323087,40528858048901),(178038844332076,179505387128668)⟩⟩]
  eps := ![![(5107/50000:ℚ),(5107/50000:ℚ),(4009/50000:ℚ)],![(949/10000:ℚ),(7529/100000:ℚ),(5107/50000:ℚ)],![(12099/25000:ℚ),(11479/100000:ℚ),(11717/100000:ℚ)],![(711/10000:ℚ),(949/10000:ℚ),(949/10000:ℚ)],![(10833/100000:ℚ),(12099/25000:ℚ),(69/625:ℚ)],![(1027/10000:ℚ),(10453/100000:ℚ),(12099/25000:ℚ)],![(7517/50000:ℚ),(7847/50000:ℚ),(16449/100000:ℚ)]]

private def path95 : Fin 14 → TransverseBlockModel := ![path95_0,path95_1,path95_2,path95_3,path95_4,path95_5,path95_6,path95_7,path95_8,path95_9,path95_10,path95_11,path95_12,path95_13]

private def cell95 : TransverseTaylorCell 14 where
  path := path95
  rounded := ![![1623426127739,827178829452,548443194814,289478806404,503767607708,-7190129343,256942103667],![827178829452,1645562326588,271907761949,-260524667878,294696147829,-10834710380,-254261694684],![548443194814,271907761949,1095154421545,-33889665250,503354698511,561811715858,1103804087146],![289478806404,-260524667878,-33889665250,2008308498816,1004336610727,1459691629578,1531970610350],![503767607708,294696147829,503354698511,1004336610727,1956007322172,455371145206,2030269932937],![-7190129343,-10834710380,561811715858,1459691629578,455371145206,2077793490898,1579165098863],![256942103667,-254261694684,1103804087146,1531970610350,2030269932937,1579165098863,3117165478224]]

private theorem path95_0_valid : path95_0.Valid P K := by
  decide +kernel

private theorem path95_1_valid : path95_1.Valid P K := by
  decide +kernel

private theorem path95_2_valid : path95_2.Valid P K := by
  decide +kernel

private theorem path95_3_valid : path95_3.Valid P K := by
  decide +kernel

private theorem path95_4_valid : path95_4.Valid P K := by
  decide +kernel

private theorem path95_5_valid : path95_5.Valid P K := by
  decide +kernel

private theorem path95_6_valid : path95_6.Valid P K := by
  decide +kernel

private theorem path95_7_valid : path95_7.Valid P K := by
  decide +kernel

private theorem path95_8_valid : path95_8.Valid P K := by
  decide +kernel

private theorem path95_9_valid : path95_9.Valid P K := by
  decide +kernel

private theorem path95_10_valid : path95_10.Valid P K := by
  decide +kernel

private theorem path95_11_valid : path95_11.Valid P K := by
  decide +kernel

private theorem path95_12_valid : path95_12.Valid P K := by
  decide +kernel

private theorem path95_13_valid : path95_13.Valid P K := by
  decide +kernel


private def cell95StepRound : Fin 14 → Fin 7 → Fin 7 → ℤ := ![![![358581869193220,178890708859173,89394440384980,14779790052932,119486269731564,-30483287615593,75394744156229],![178890708859173,358194655774363,44614899080836,-105257467992073,14654142813676,-61171276049952,-74777802207679],![89394440384980,44614899080836,209161669360795,12005782236907,101191864176614,106950798294975,196258754017460],![14779790052932,-105257467992073,12005782236907,398890331040967,199380151522997,296418176071441,288461408359405],![119486269731564,14654142813676,101191864176614,199380151522997,398366615185519,109919397819180,387074394944328],![-30483287615593,-61171276049952,106950798294975,296418176071441,109919397819180,404944231735372,293997702216715],![75394744156229,-74777802207679,196258754017460,288461408359405,387074394944328,293997702216715,583099006408460]],![![298971786743710,148905442176092,79323133875773,20525520361551,98465907456048,-20211321419446,59947263459340],![148905442176092,298473568080666,39524016245036,-79189690163348,20365387044399,-40665443569311,-58990190004669],![79323133875773,39524016245036,180446829936552,6984758855263,86353712086419,92109431545642,171640081545632],![20525520361551,-79189690163348,6984758855263,338384492736508,169006214984585,249554741014007,248082490373478],![98465907456048,20365387044399,86353712086419,169006214984585,337054764718472,89159687481457,331344649191545],![-20211321419446,-40665443569311,92109431545642,249554741014007,89159687481457,344632528058269,253407979115163],![59947263459340,-58990190004669,171640081545632,248082490373478,331344649191545,253407979115163,502503166066430]],![![245909252758803,122464528296305,69937117074695,24684259536055,79863537087932,-11772999213816,46496346579350],![122464528296305,245620965098912,34806684348300,-57168454829661,24548428090892,-23778983574419,-45419498434516],![69937117074695,34806684348300,153823001383954,2953046235892,72717252487600,78426428293882,148393929392102],![24684259536055,-57168454829661,2953046235892,284146523949269,141837029185958,208028437617213,211126085182762],![79863537087932,24548428090892,72717252487600,141837029185958,281966166365525,71416155102938,280855021532133],![-11772999213816,-23778983574419,78426428293882,208028437617213,71416155102938,290510862304629,216213367338552],![46496346579350,-45419498434516,148393929392102,211126085182762,280855021532133,216213367338552,428512953463379]],![![198976077074603,99306541270179,61195580047590,27402415313996,63503429306690,-5007861445024,34891880196335],![99306541270179,199132719405259,30429670564441,-38833284294972,27362697290514,-10172213559097,-33864669035776],![61195580047590,30429670564441,129499760129757,-388920302078,60384577543951,65998520774307,127038378851849],![27402415313996,-38833284294972,-388920302078,235967461155406,117750218362603,171523105191220,177896694379794],![63503429306690,27362697290514,60384577543951,117750218362603,232916068986852,56155689442207,235737694572821],![-5007861445024,-10172213559097,65998520774307,171523105191220,56155689442207,242383944577073,182717335385572],![34891880196335,-33864669035776,127038378851849,177896694379794,235737694572821,182717335385572,361785939418086]],![![157752187037589,79160200603121,53061176291294,28845117377319,49218962862841,262967464023,24988220667360],![79160200603121,158487553347808,26364597260321,-23794007787299,28982740976816,526116515263,-24113279074444],![53061176291294,26364597260321,107400932725324,-3078818713258,49302659146923,54767103576203,107485745925838],![28845117377319,-23794007787299,-3078818713258,193324571237617,96456284250169,139540311325500,148082435145246],![49218962862841,28982740976816,49302659146923,96456284250169,189424793597550,43109700224760,195510455796816],![262967464023,526116515263,54767103576203,139540311325500,43109700224760,199718137753405,152606749216183],![24988220667360,-24113279074444,107485745925838,148082435145246,195510455796816,152606749216183,301761831668554]],![![121878446215973,61776487218226,45498091454968,29159972146204,36881236861895,4201893136315,16673860557476],![61776487218226,123278243602668,22585598322932,-11765617392705,29495665911761,8584388095369,-16041228970599],![45498091454968,22585598322932,87461734771596,-5145685936553,39425757735289,44680332842002,89659792273419],![29159972146204,-11765617392705,-5145685936553,155811306440798,77759457905054,111694807423568,121470891278940],![36881236861895,29495665911761,39425757735289,77759457905054,151147664113382,32103792915754,159822813692652],![4201893136315,8584388095369,44680332842002,111694807423568,32103792915754,162094952572831,125668089572291],![16673860557476,-16041228970599,89659792273419,121470891278940,159822813692652,125668089572291,248024654621814]],![![91031775686282,46929013594951,38473259412135,28480335222651,26374114879890,6957141037157,9845559209283],![46929013594951,93107142406318,19070784101002,-2459176867671,29009751636945,14276595960946,-9506372349389],![38473259412135,19070784101002,69626446824571,-6616704275240,30714412074712,35692290022332,73491178981872],![28480335222651,-2459176867671,-6616704275240,123027581011931,61450512596656,87606047572144,97838668717922],![26374114879890,29009751636945,30714412074712,61450512596656,117739925088347,22949873804809,128318027991372],![6957141037157,14276595960946,35692290022332,87606047572144,22949873804809,129103122620776,101676731883566],![9845559209283,-9506372349389,73491178981872,97838668717922,128318027991372,101676731883566,200161496796369]],![![64938627934611,34417481651289,31954345317525,26917527206264,17603957655966,8656483422480,4417934946243],![34417481651289,67628053481156,15801906309771,4372840089718,27613430324863,17836806552775,-4387335471092],![31954345317525,15801906309771,53849844629061,-7511647138682,23134685479307,27762209878410,58919232146475],![26917527206264,4372840089718,-7511647138682,94625580799396,47345712486430,66942469419752,76992930604607],![17603957655966,27613430324863,23134685479307,47345712486430,88908083353804,15483800665879,100685984016368],![8656483422480,17836806552775,27762209878410,66942469419752,15483800665879,100382295408591,80438656552911],![4417934946243,-4387335471092,58919232146475,76992930604607,100685984016368,80438656552911,157816811045049]],![![43376362359500,24067936202168,25911981427615,24563685627709,10499611912162,9408915833920,322708072595],![24067936202168,46545481443873,12764885029849,8940385539926,25379410118505,19464416517555,-581322254840],![25911981427615,12764885029849,40096481723616,-7846654939873,16658790987339,20854919837453,45889284353007],![24563685627709,8940385539926,-7846654939873,70304639224540,35283304558443,49417427752287,58765080417624],![10499611912162,25379410118505,16658790987339,35283304558443,64404800577136,9563710352952,76654393678885],![9408915833920,19464416517555,20854919837453,49417427752287,9563710352952,75618727193308,61784054692228],![322708072595,-581322254840,45889284353007,58765080417624,76654393678885,61784054692228,120681284488155]],![![26166492416833,15728132365512,20317440803737,21492841915911,5010086328822,9306244451185,-2492690880275],![15728132365512,29608035372326,9949433911794,11419128048929,22363424386214,19326095879294,1997415556784],![20317440803737,9949433911794,28340950988461,-7632964728018,11263955612893,14939883411324,34354255157221],![21492841915911,11419128048929,-7632964728018,49808911959278,25122637286894,34786251584818,43012507787500],![5010086328822,22363424386214,11263955612893,25122637286894,44027230744431,5067233609378,55989503035083],![9306244451185,19326095879294,14939883411324,34786251584818,5067233609378,54542776387289,45569044944832],![-2492690880275,1997415556784,34354255157221,43012507787500,55989503035083,45569044944832,88494624085347]],![![13176260427163,9267861216766,15144275761002,17762705894518,1106412135557,8425204493911,-4065791812613],![9267861216766,16608026477493,7350394174427,11954459878596,18609178542102,17560572032640,3419394423963],![15144275761002,7350394174427,18567727876136,-6878506446914,6932370513753,9990953070152,24273669444258],![17762705894518,11954459878596,-6878506446914,32922467826156,16740506093218,22841513367817,29614747471900],![1106412135557,18609178542102,6932370513753,16740506093218,27614196961569,1890110126651,38490979247253],![8425204493911,17560572032640,9990953070152,22841513367817,1890110126651,36923893254265,31671918880509],![-4065791812613,3419394423963,24273669444258,29614747471900,38490979247253,31671918880509,61039539118590]],![![4314426269093,4575173196736,10366822870101,13415598038112,-1220036463853,6828288441151,-4419662327840],![4575173196736,7375796250818,4967043998254,10664033123779,14147050860144,14280917874043,3741584673948],![10366822870101,4967043998254,10771999935736,-5586697848258,3651222546902,5986479751573,15613079378668],![13415598038112,10664033123779,-5586697848258,19468182972524,10030683088683,13411617284231,18472246609447],![-1220036463853,14147050860144,3651222546902,10030683088683,15045438487494,-56278666200,23990255368540],![6828288441151,14280917874043,5986479751573,13411617284231,-56278666200,22569210249611,19991848741669],![-4419662327840,3741584673948,15613079378668,18472246609447,23990255368540,19991848741669,38139597895776]],![![-468020349891,1556151369190,5961142977442,8479622705686,-1956602814567,4565080561068,-3563818362872],![1556151369190,1779588599224,2804411956235,7640078046402,8996715588800,9577426850163,3008384033764],![5961142977442,2804411956235,4959593067099,-3757813423340,1412186255452,2908714902834,8343788467487],![8479622705686,7640078046402,-3757813423340,9304088508855,4901135520074,6357120508083,9504633064420],![-1956602814567,8996715588800,1412186255452,4901135520074,6239347674850,-847084516414,12347185560001],![4565080561068,9577426850163,2908714902834,6357120508083,-847084516414,11319657835710,10447171380609],![-3563818362872,3008384033764,8343788467487,9504633064420,12347185560001,10447171380609,19656392986491]],![![-1179416028419,133171432477,1904387114735,2969415005305,-1069279233011,1673121509746,-1494450793208],![133171432477,-277502752750,873436645606,2952106722184,3168124243587,3519870095191,1253224430134],![1904387114735,873436645606,1147448192564,-1388838826155,211251864106,743649656607,2442917211064],![2969415005305,2952106722184,-1388838826155,2322359952496,1272762885692,1569603446158,2649790957336],![-1069279233011,3168124243587,211251864106,1272762885692,1152226317145,-544643157372,3448574309140],![1673121509746,3519870095191,743649656607,1569603446158,-544643157372,3049150946606,2974448941785],![-1494450793208,1253224430134,2442917211064,2649790957336,3448574309140,2974448941785,5488180161662]]]

private theorem cell95StepRound0_valid :
    ∀ (a b : Fin 7), a≤b → (cell95StepRound (0 : Fin 14) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (0 : Fin 14) * (cell95.path (0 : Fin 14)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (0 : Fin 14) * (cell95.path (0 : Fin 14)).matrix K a b) ≤ (cell95StepRound (0 : Fin 14) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell95StepRound1_valid :
    ∀ (a b : Fin 7), a≤b → (cell95StepRound (1 : Fin 14) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (1 : Fin 14) * (cell95.path (1 : Fin 14)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (1 : Fin 14) * (cell95.path (1 : Fin 14)).matrix K a b) ≤ (cell95StepRound (1 : Fin 14) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell95StepRound2_valid :
    ∀ (a b : Fin 7), a≤b → (cell95StepRound (2 : Fin 14) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (2 : Fin 14) * (cell95.path (2 : Fin 14)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (2 : Fin 14) * (cell95.path (2 : Fin 14)).matrix K a b) ≤ (cell95StepRound (2 : Fin 14) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell95StepRound3_valid :
    ∀ (a b : Fin 7), a≤b → (cell95StepRound (3 : Fin 14) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (3 : Fin 14) * (cell95.path (3 : Fin 14)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (3 : Fin 14) * (cell95.path (3 : Fin 14)).matrix K a b) ≤ (cell95StepRound (3 : Fin 14) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell95StepRound4_valid :
    ∀ (a b : Fin 7), a≤b → (cell95StepRound (4 : Fin 14) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (4 : Fin 14) * (cell95.path (4 : Fin 14)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (4 : Fin 14) * (cell95.path (4 : Fin 14)).matrix K a b) ≤ (cell95StepRound (4 : Fin 14) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell95StepRound5_valid :
    ∀ (a b : Fin 7), a≤b → (cell95StepRound (5 : Fin 14) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (5 : Fin 14) * (cell95.path (5 : Fin 14)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (5 : Fin 14) * (cell95.path (5 : Fin 14)).matrix K a b) ≤ (cell95StepRound (5 : Fin 14) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell95StepRound6_valid :
    ∀ (a b : Fin 7), a≤b → (cell95StepRound (6 : Fin 14) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (6 : Fin 14) * (cell95.path (6 : Fin 14)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (6 : Fin 14) * (cell95.path (6 : Fin 14)).matrix K a b) ≤ (cell95StepRound (6 : Fin 14) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell95StepRound7_valid :
    ∀ (a b : Fin 7), a≤b → (cell95StepRound (7 : Fin 14) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (7 : Fin 14) * (cell95.path (7 : Fin 14)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (7 : Fin 14) * (cell95.path (7 : Fin 14)).matrix K a b) ≤ (cell95StepRound (7 : Fin 14) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell95StepRound8_valid :
    ∀ (a b : Fin 7), a≤b → (cell95StepRound (8 : Fin 14) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (8 : Fin 14) * (cell95.path (8 : Fin 14)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (8 : Fin 14) * (cell95.path (8 : Fin 14)).matrix K a b) ≤ (cell95StepRound (8 : Fin 14) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell95StepRound9_valid :
    ∀ (a b : Fin 7), a≤b → (cell95StepRound (9 : Fin 14) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (9 : Fin 14) * (cell95.path (9 : Fin 14)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (9 : Fin 14) * (cell95.path (9 : Fin 14)).matrix K a b) ≤ (cell95StepRound (9 : Fin 14) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell95StepRound10_valid :
    ∀ (a b : Fin 7), a≤b → (cell95StepRound (10 : Fin 14) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (10 : Fin 14) * (cell95.path (10 : Fin 14)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (10 : Fin 14) * (cell95.path (10 : Fin 14)).matrix K a b) ≤ (cell95StepRound (10 : Fin 14) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell95StepRound11_valid :
    ∀ (a b : Fin 7), a≤b → (cell95StepRound (11 : Fin 14) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (11 : Fin 14) * (cell95.path (11 : Fin 14)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (11 : Fin 14) * (cell95.path (11 : Fin 14)).matrix K a b) ≤ (cell95StepRound (11 : Fin 14) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell95StepRound12_valid :
    ∀ (a b : Fin 7), a≤b → (cell95StepRound (12 : Fin 14) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (12 : Fin 14) * (cell95.path (12 : Fin 14)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (12 : Fin 14) * (cell95.path (12 : Fin 14)).matrix K a b) ≤ (cell95StepRound (12 : Fin 14) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell95StepRound13_valid :
    ∀ (a b : Fin 7), a≤b → (cell95StepRound (13 : Fin 14) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (13 : Fin 14) * (cell95.path (13 : Fin 14)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (13 : Fin 14) * (cell95.path (13 : Fin 14)).matrix K a b) ≤ (cell95StepRound (13 : Fin 14) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell95Step_valid (i : Fin 14) :
    ∀ (a b : Fin 7), a≤b → (cell95StepRound i a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator i * (cell95.path i).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator i * (cell95.path i).matrix K a b) ≤ (cell95StepRound i a b : ℚ) + 1 := by
  fin_cases i
  · exact cell95StepRound0_valid
  · exact cell95StepRound1_valid
  · exact cell95StepRound2_valid
  · exact cell95StepRound3_valid
  · exact cell95StepRound4_valid
  · exact cell95StepRound5_valid
  · exact cell95StepRound6_valid
  · exact cell95StepRound7_valid
  · exact cell95StepRound8_valid
  · exact cell95StepRound9_valid
  · exact cell95StepRound10_valid
  · exact cell95StepRound11_valid
  · exact cell95StepRound12_valid
  · exact cell95StepRound13_valid

private theorem cell95Step_bounds : ∀ (a b : Fin 7), a≤b →
    1000 * ((cell95.rounded a b : ℚ) - 1) ≤ (∑ i : Fin 14, (cell95StepRound i a b : ℚ)) ∧
    (∑ i : Fin 14, (cell95StepRound i a b : ℚ)) + 14 ≤ 1000 * ((cell95.rounded a b : ℚ) + 1) := by
  decide +kernel

private theorem cell95_round0 : ∀ (b : Fin 7), 0≤b →
    |transverseScale*cell95.matrix K 0 b-(cell95.rounded 0 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell95Step_bounds 0 b hb
  exact transverse_round_of_weighted_steps cell95 K 0 b (fun i => cell95StepRound i 0 b)
    (fun i => cell95Step_valid i 0 b hb) hRound.1 hRound.2

private theorem cell95_round1 : ∀ (b : Fin 7), 1≤b →
    |transverseScale*cell95.matrix K 1 b-(cell95.rounded 1 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell95Step_bounds 1 b hb
  exact transverse_round_of_weighted_steps cell95 K 1 b (fun i => cell95StepRound i 1 b)
    (fun i => cell95Step_valid i 1 b hb) hRound.1 hRound.2

private theorem cell95_round2 : ∀ (b : Fin 7), 2≤b →
    |transverseScale*cell95.matrix K 2 b-(cell95.rounded 2 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell95Step_bounds 2 b hb
  exact transverse_round_of_weighted_steps cell95 K 2 b (fun i => cell95StepRound i 2 b)
    (fun i => cell95Step_valid i 2 b hb) hRound.1 hRound.2

private theorem cell95_round3 : ∀ (b : Fin 7), 3≤b →
    |transverseScale*cell95.matrix K 3 b-(cell95.rounded 3 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell95Step_bounds 3 b hb
  exact transverse_round_of_weighted_steps cell95 K 3 b (fun i => cell95StepRound i 3 b)
    (fun i => cell95Step_valid i 3 b hb) hRound.1 hRound.2

private theorem cell95_round4 : ∀ (b : Fin 7), 4≤b →
    |transverseScale*cell95.matrix K 4 b-(cell95.rounded 4 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell95Step_bounds 4 b hb
  exact transverse_round_of_weighted_steps cell95 K 4 b (fun i => cell95StepRound i 4 b)
    (fun i => cell95Step_valid i 4 b hb) hRound.1 hRound.2

private theorem cell95_round5 : ∀ (b : Fin 7), 5≤b →
    |transverseScale*cell95.matrix K 5 b-(cell95.rounded 5 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell95Step_bounds 5 b hb
  exact transverse_round_of_weighted_steps cell95 K 5 b (fun i => cell95StepRound i 5 b)
    (fun i => cell95Step_valid i 5 b hb) hRound.1 hRound.2

private theorem cell95_round6 : ∀ (b : Fin 7), 6≤b →
    |transverseScale*cell95.matrix K 6 b-(cell95.rounded 6 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell95Step_bounds 6 b hb
  exact transverse_round_of_weighted_steps cell95 K 6 b (fun i => cell95StepRound i 6 b)
    (fun i => cell95Step_valid i 6 b hb) hRound.1 hRound.2

private theorem cell95_valid : (cell95).ShiftValid P K 0 := by
  refine TransverseTaylorCell.shiftValid_of_upper_rounding ?_ ?_ ?_ ?_ ?_
  · intro j
    fin_cases j
    · exact path95_0_valid
    · exact path95_1_valid
    · exact path95_2_valid
    · exact path95_3_valid
    · exact path95_4_valid
    · exact path95_5_valid
    · exact path95_6_valid
    · exact path95_7_valid
    · exact path95_8_valid
    · exact path95_9_valid
    · exact path95_10_valid
    · exact path95_11_valid
    · exact path95_12_valid
    · exact path95_13_valid
  · decide +kernel
  · decide +kernel
  · intro a
    fin_cases a
    · exact cell95_round0
    · exact cell95_round1
    · exact cell95_round2
    · exact cell95_round3
    · exact cell95_round4
    · exact cell95_round5
    · exact cell95_round6
  · decide +kernel

private def spatial95 : Fin 3 → Fin 3 → RatInterval := ![![⟨(-249/400:ℚ),(-21/40:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-249/400:ℚ),(-21/40:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-249/400:ℚ),(-21/40:ℚ)⟩]]

private theorem spatial95_matches : ∀ a b, spatial95 a b =
    transverseDiagMeanContractBox (transverseMeanContractBox (seedBox 95) M) D a b := by
  decide +kernel

private theorem cell95_path_matches : ∀ (j : Fin 14) (r : Fin 7) (l : Fin 3),
    ((cell95).path j).bounds r l =
      transverseCoupledDiagonalPathBlocks spatial95 D M (transverseMeshInterval j) r l := by
  decide +kernel

theorem seed95_slack : SeedSlack 95 := by
  intro p k hp hk Y hY hM hD hBox
  have hp₂ : 2<p := (by norm_num [P] : (2:ℝ)<P.lo).trans_le hp.1
  have hLeaf (a b : Fin 3) : (spatial95 a b).Contains (Y a b) := by
    rw [spatial95_matches]
    exact transverseDiagMeanContractBox_contains (transverseMeanContractBox_contains hY hM) hD a b
  apply TransverseTaylorCell.sound_shifted (c:=cell95) (P:=P) (K:=K)
    (by norm_num) cell95_valid hp hk hp₂ (by norm_num) (by norm_num) (by norm_num) hBox
  · exact (seamTransverseSquares_le_box hBox).trans (by norm_num : _≤((13227/160000:ℚ):ℝ))
  · norm_num [P,budget,transverseScale]
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro j t ht r l
    rw [cell95_path_matches]
    have ht' : (transverseMeshInterval j).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(j.val:ℝ)/((14:ℕ):ℝ) := by positivity
    have right : ((j.val+1:ℕ):ℝ)/((14:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt j.isLt)
    exact transverseCoupledDiagonalPathBlocks_contains hLeaf hM hD ht'
      (left.trans ht.1) (ht.2.trans right) r l

end HlawkaSchatten.MiddlePrimal.Hlawka320StrongSlice2Repair0
end
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MiddlePrimal
open HlawkaSchatten.MiddlePrimal.Hlawka320StrongSlice2Repair0

private theorem seamPublicOrbit (Y : Triple) : orbitAverage Y=(fun i j => if j=i then (Y 0 0+Y 1 1+Y 2 2)/3 else (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6) := by
  funext i j
  exact orbitAverage_apply Y i j

private theorem seamPublicSeed_iff (code : Fin 512) (Y : Triple) :
    (∀ (i j : Fin 3),
      let lo : ℚ := if i=j then -(18/25:ℚ) else (18/25:ℚ)
      let hi : ℚ := if i=j then -(21/40:ℚ) else (91/100:ℚ)
      let mid := (lo+hi)/2
      if (code.val:ℕ).testBit (8-(i.val*3+j.val))
        then (mid:ℝ)≤Y i j ∧ Y i j≤(hi:ℝ)
        else (lo:ℝ)≤Y i j ∧ Y i j≤(mid:ℝ)) ↔
    (∀ i j,(seamTransverseGridCell ((21/40:ℚ)) ((18/25:ℚ)) ((18/25:ℚ)) ((91/100:ℚ)) code i j).Contains (Y i j)) := by
  constructor <;> intro H i j
  all_goals
    have h := H i j
    by_cases he : i=j
    · subst j
      cases hb : code.val.testBit (8-(i.val*3+i.val)) <;>
        simpa [seamTransverseGridCell,seamTransverseEntry,decodedMiddleCell,halfInterval,
          RatInterval.Contains,HlawkaSchatten.MiddlePrimal.midpoint,hb] using h
    · cases hb : code.val.testBit (8-(i.val*3+j.val)) <;>
      simpa [seamTransverseGridCell,seamTransverseEntry,decodedMiddleCell,halfInterval,
        RatInterval.Contains,HlawkaSchatten.MiddlePrimal.midpoint,he,hb] using h

theorem solution (r : Fin 1) (p k : ℝ) (Y : Fin 3 → Fin 3 → ℝ) :
    ((16/5:ℚ):ℝ)≤p → p≤((13/4:ℚ):ℝ) → ((11629/10000:ℚ):ℝ)≤k → k≤((11993/10000:ℚ):ℝ) →
    (∀ i j, if i=j then -((18/25:ℚ):ℝ)≤Y i j ∧ Y i j≤-((21/40:ℚ):ℝ)
      else ((18/25:ℚ):ℝ)≤Y i j ∧ Y i j≤((91/100:ℚ):ℝ)) → (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6=((41/50:ℚ):ℝ) →
    (((-121/200:ℚ):ℝ)≤(Y 0 0+Y 1 1+Y 2 2)/3 ∧ (Y 0 0+Y 1 1+Y 2 2)/3≤((-117/200:ℚ):ℝ)) →
    (∀ (i j : Fin 3),
      let lo : ℚ := if i=j then -(18/25:ℚ) else (18/25:ℚ)
      let hi : ℚ := if i=j then -(21/40:ℚ) else (91/100:ℚ)
      let mid := (lo+hi)/2
      if ((311 >>> (9*r.val)) % 512:ℕ).testBit (8-(i.val*3+j.val))
        then (mid:ℝ)≤Y i j ∧ Y i j≤(hi:ℝ)
        else (lo:ℝ)≤Y i j ∧ Y i j≤(mid:ℝ)) →
    tripleDeficit p k (fun i j => if j=i then (Y 0 0+Y 1 1+Y 2 2)/3 else (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6)-((0:ℚ):ℝ)≤tripleDeficit p k Y := by
  intro hp0 hp1 hk0 hk1 hb hm hd hSeed
  have hp : P.Contains p := ⟨hp0,hp1⟩
  have hk : K.Contains k := ⟨hk0,hk1⟩
  have hmean : M.Contains (averageOffDiagonal Y) := ⟨le_of_eq hm.symm,le_of_eq hm⟩
  rw [←seamPublicOrbit Y]
  fin_cases r
  · have hs : ∀ a b,(seedBox 95 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 95) Y).mp hSeed
    exact seed95_slack hp hk hs hmean hd hb

#print axioms solution

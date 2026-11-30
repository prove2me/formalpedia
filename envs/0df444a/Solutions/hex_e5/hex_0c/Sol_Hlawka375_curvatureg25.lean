-- Prove2me | solution 1 for Hlawka375.curvatureg25
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:16:04.916173+00:00
-- url     : https://prove2.me/submissions/8e5dceac-85c6-4f39-9b7d-348943c6745f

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

open HlawkaSchatten.Threshold HlawkaSchatten.MatrixCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem crossMatrix_swap {n : ℕ} (s : Bool) (a b c d e g : ℚ)
    (f h : Fin n → ℚ) (i j : Fin n) :
    crossMatrix s a b c d e g f h i j=crossMatrix s a b c d e g f h j i := by
  simp only [crossMatrix,rankOne]
  ring

private theorem transverseTaylorCell_matrix_swap {n : ℕ} (c : TransverseTaylorCell n)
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
  unfold TransverseBlockModel.part
  exact crossMatrix_swap _ _ _ _ _ _ _ _ _ _ _

theorem TransverseTaylorCell.valid_of_upper_rounding {n : ℕ} {c : TransverseTaylorCell n}
    {P K : RatInterval} (hPath : ∀ i, (c.path i).Valid P K)
    (hSymm : ∀ a b,c.rounded a b=c.rounded b a)
    (hRound : ∀ a b,a≤b → |transverseScale*c.matrix K a b-(c.rounded a b:ℚ)|≤1)
    (hCheck : check 7 (fun a b => c.rounded a b-(if a=b then (7:ℤ) else 0))=true) : c.Valid P K := by
  refine ⟨hPath,hSymm,?_,hCheck⟩
  intro a b
  rcases le_total a b with hab | hba
  · exact hRound a b hab
  · rw [transverseTaylorCell_matrix_swap c K a b,hSymm a b]
    exact hRound b a hba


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

open HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal.HlawkaSeamTaylor375To398

set_option maxRecDepth 14000
set_option maxHeartbeats 30000000
set_option Elab.async false

def seamIntegratedP : RatInterval := ⟨(15/4:ℚ),(199/50:ℚ)⟩
def seamIntegratedK (i : Fin 2) : RatInterval := RatInterval.point (![(17111/12500:ℚ),(147/100:ℚ)] i)
def seamIntegratedKRange : RatInterval := ⟨(17111/12500:ℚ),(147/100:ℚ)⟩
def seamIntegratedMean : RatInterval := ⟨(41/50:ℚ),(41/50:ℚ)⟩

def seedBox (i : Fin 104) : Fin 3 → Fin 3 → RatInterval :=
  seamTransverseGridCell ((21/40:ℚ)) ((7/10:ℚ)) ((18/25:ℚ)) ((91/100:ℚ)) (middleHessianRepresentative i)

abbrev SeedGrowth (i : Fin 104) := SeamIntegratedGrowthOn ((21/40:ℚ)) ((7/10:ℚ)) ((18/25:ℚ)) ((91/100:ℚ))
  seamIntegratedP seamIntegratedMean seamIntegratedK (seedBox i)

end HlawkaSchatten.MiddlePrimal.HlawkaSeamTaylor375To398
end

section

open HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal.HlawkaSeamTaylor375To398

set_option maxRecDepth 14000
set_option maxHeartbeats 30000000
set_option Elab.async false


local instance : DecidableEq RatInterval :=
  fun x y => decidable_of_iff (x.lo=y.lo ∧ x.hi=y.hi) (by cases x; cases y; simp)


private def seamIntegratedPath80Step0 : TransverseBlockModel where
  bounds := ![![⟨(-469/720:ℚ),(-133/240:ℚ)⟩,⟨(983/1200:ℚ),(167/200:ℚ)⟩,⟨(983/1200:ℚ),(167/200:ℚ)⟩],![⟨(241/300:ℚ),(41/50:ℚ)⟩,⟨(-77/120:ℚ),(-791/1440:ℚ)⟩,⟨(983/1200:ℚ),(167/200:ℚ)⟩],![⟨(547/3600:ℚ),(319/1200:ℚ)⟩,⟨(107/600:ℚ),(2057/7200:ℚ)⟩,⟨(983/600:ℚ),(167/100:ℚ)⟩],![⟨(983/1200:ℚ),(167/200:ℚ)⟩,⟨(241/300:ℚ),(41/50:ℚ)⟩,⟨(-77/120:ℚ),(-791/1440:ℚ)⟩],![⟨(151/900:ℚ),(61/225:ℚ)⟩,⟨(649/400:ℚ),(397/240:ℚ)⟩,⟨(107/600:ℚ),(2057/7200:ℚ)⟩],![⟨(649/400:ℚ),(397/240:ℚ)⟩,⟨(1199/7200:ℚ),(1943/7200:ℚ)⟩,⟨(107/600:ℚ),(2057/7200:ℚ)⟩],![⟨(437/450:ℚ),(157/144:ℚ)⟩,⟨(7097/7200:ℚ),(1591/1440:ℚ)⟩,⟨(599/600:ℚ),(8069/7200:ℚ)⟩]]
  powers := ![⟨![⟨(954308493282,1093078865091),(1815869266199,2004016525869)⟩,⟨(4520866074041,4733103693885),(4878790533011,5085390214997)⟩,⟨(4520866074041,4733103693885),(4878790533011,5085390214997)⟩],![⟨(3107477483922,3559350027088),(4279606964862,4723028932448)⟩,⟨(6737163671138,7053448108376),(6997440615313,7293757703749)⟩,⟨(6737163671138,7053448108376),(6997440615313,7293757703749)⟩],⟨(9993077122799,9993138108064),(14064803215108,14107519470613)⟩⟩,⟨![⟨(4182974679101,4399053101780),(4539198056317,4751185057787)⟩,⟨(921424351781,1057553794329),(1710376523911,1894133332349)⟩,⟨(4520866074041,4733103693885),(4878790533011,5085390214997)⟩],![⟨(6481770649939,6816597151567),(6750740714333,7066009901526)⟩,⟨(3053737504981,3504890747711),(4154060034464,4600357562120)⟩,⟨(6737163671138,7053448108376),(6997440615313,7293757703749)⟩],⟨(9353907334903,9359414470423),(13187486497013,13219966094570)⟩⟩,⟨![⟨(5534846815,8537251901),(51279709860,69548119040)⟩,⟨(10469006238,15564027068),(68310764401,91123781129)⟩,⟨(63680798867377,71338015597689),(68420582431291,76985964512481)⟩],![⟨(239737490316,369784279947),(725649140639,984161824421)⟩,⟨(329185277872,489392064272),(836923099211,1116421371953)⟩,⟨(23724876918039,26577644592010),(24533178827239,27604419130296)⟩],⟨(247630365002222,254797792061515),(345156555049677,356196807329329)⟩⟩,⟨![⟨(4520866074041,4733103693885),(4878790533011,5085390214997)⟩,⟨(4182974679101,4399053101780),(4539198056317,4751185057787)⟩,⟨(921424351781,1057553794329),(1710376523911,1894133332349)⟩],![⟨(6737163671138,7053448108376),(6997440615313,7293757703749)⟩,⟨(6481770649939,6816597151567),(6750740714333,7066009901526)⟩,⟨(3053737504981,3504890747711),(4154060034464,4600357562120)⟩],⟨(9353907334903,9359414470423),(13187486497013,13219966094570)⟩⟩,⟨![⟨(8211888852,12380954912),(55453162780,74869069981)⟩,⟨(61403431976849,68633339003884),(66019501987500,74121717662759)⟩,⟨(10469006238,15564027068),(68310764401,91123781129)⟩],![⟨(291725361678,439830423103),(754452127335,1018609693016)⟩,⟨(23325084974384,26071481883048),(24127577197240,27088623983244)⟩,⟨(329185277872,489392064272),(836923099211,1116421371953)⟩],⟨(232503540021325,239099109059358),(323287878677518,333434541431677)⟩⟩,⟨![⟨(61403431976849,68633339003884),(66019501987500,74121717662759)⟩,⟨(7971077155,12038574787),(54442543974,73582771349)⟩,⟨(10469006238,15564027068),(68310764401,91123781129)⟩],![⟨(23325084974384,26071481883048),(24127577197240,27088623983244)⟩,⟨(287437640763,434111910658),(747580220449,1010405106165)⟩,⟨(329185277872,489392064272),(836923099211,1116421371953)⟩],⟨(232501959996681,239097469767377),(323278175955547,333424445212414)⟩⟩,⟨![⟨(8898776808737,8958977832065),(13828158574615,14105805721966)⟩,⟨(9442660795835,9474006055743),(14534624901725,14871836303765)⟩,⟨(9933831213316,9937643089961),(15331232555127,15738347555564)⟩],![⟨(9436098548818,9499934601915),(11632954529726,11866525516277)⟩,⟨(9718735693871,9750997394559),(11906618900160,12182859097622)⟩,⟨(9967026950298,9970851565035),(12206822606527,12530970099100)⟩],⟨(60595218205018,61573622609100),(134112399722362,137243826025078)⟩⟩]
  eps := ![![(1459/25000:ℚ),(1459/25000:ℚ),(309/25000:ℚ)],![(357/6250:ℚ),(8/625:ℚ),(701/12500:ℚ)],![(7677/25000:ℚ),(2031/50000:ℚ),(773/20000:ℚ)],![(8/625:ℚ),(701/12500:ℚ),(357/6250:ℚ)],![(3799/100000:ℚ),(14287/50000:ℚ),(3901/100000:ℚ)],![(19/500:ℚ),(3901/100000:ℚ),(7163/25000:ℚ)],![(1657/25000:ℚ),(6671/100000:ℚ),(53/800:ℚ)]]

private def seamIntegratedPath80Step1 : TransverseBlockModel where
  bounds := ![![⟨(-119/180:ℚ),(-203/360:ℚ)⟩,⟨(491/600:ℚ),(17/20:ℚ)⟩,⟨(491/600:ℚ),(17/20:ℚ)⟩],![⟨(59/75:ℚ),(983/1200:ℚ)⟩,⟨(-917/1440:ℚ),(-49/90:ℚ)⟩,⟨(491/600:ℚ),(17/20:ℚ)⟩],![⟨(113/900:ℚ),(919/3600:ℚ)⟩,⟨(1313/7200:ℚ),(11/36:ℚ)⟩,⟨(491/300:ℚ),(17/10:ℚ)⟩],![⟨(491/600:ℚ),(17/20:ℚ)⟩,⟨(59/75:ℚ),(983/1200:ℚ)⟩,⟨(-917/1440:ℚ),(-49/90:ℚ)⟩],![⟨(283/1800:ℚ),(199/720:ℚ)⟩,⟨(321/200:ℚ),(1001/600:ℚ)⟩,⟨(1313/7200:ℚ),(11/36:ℚ)⟩],![⟨(321/200:ℚ),(1001/600:ℚ)⟩,⟨(557/3600:ℚ),(493/1800:ℚ)⟩,⟨(1313/7200:ℚ),(11/36:ℚ)⟩],![⟨(1699/1800:ℚ),(3941/3600:ℚ)⟩,⟨(3503/3600:ℚ),(2023/1800:ℚ)⟩,⟨(7211/7200:ℚ),(52/45:ℚ)⟩]]
  powers := ![⟨![⟨(1022704761270,1166744505339),(1926159894794,2118503623147)⟩,⟨(4502589581675,4715072842965),(5237057284166,5436519766726)⟩,⟨(4502589581675,4715072842965),(5237057284166,5436519766726)⟩],![⟨(3216349269838,3669346208155),(4407003784434,4847081236490)⟩,⟨(6723600156807,7040895895849),(7248522192617,7524594832838)⟩,⟨(6723600156807,7040895895849),(7248522192617,7524594832838)⟩],⟨(10048381539056,10048812728425),(15740261743304,15803872079018)⟩⟩,⟨![⟨(3848107341690,4066448775659),(4520866074041,4733103693885)⟩,⟨(889396079946,1022882832497),(1659385295951,1840880779905)⟩,⟨(4502589581675,4715072842965),(5237057284166,5436519766726)⟩],![⟨(6218214247920,6571035438977),(6737163671138,7053448108376)⟩,⟨(3000461577497,3450791729788),(4091980451267,4539541348750)⟩,⟨(6723600156807,7040895895849),(7248522192617,7524594832838)⟩],⟨(8709169030086,8719782660522),(13737450827196,13776288219578)⟩⟩,⟨![⟨(2590401108,4174791137),(43642717227,59744618163)⟩,⟨(11442219480,16923721164),(89260421615,117243342552)⟩,⟨(63438205620925,71049617605770),(73144799732710,82639314703214)⟩],![⟨(164321787065,264827380371),(669708422818,916796124110)⟩,⟨(344069213505,508898770833),(956045507563,1255763404507)⟩,⟨(23682656475969,26524137466327),(25309619284674,28594918582428)⟩],⟨(245984668734348,253089458524485),(390302007461891,403226720628169)⟩⟩,⟨![⟨(4502589581675,4715072842965),(5237057284166,5436519766726)⟩,⟨(3848107341690,4066448775659),(4520866074041,4733103693885)⟩,⟨(889396079946,1022882832497),(1659385295951,1840880779905)⟩],![⟨(6723600156807,7040895895849),(7248522192617,7524594832838)⟩,⟨(6218214247920,6571035438977),(6737163671138,7053448108376)⟩,⟨(3000461577497,3450791729788),(4091980451267,4539541348750)⟩],⟨(8709169030086,8719782660522),(13737450827196,13776288219578)⟩⟩,⟨![⟨(6340528266,9703473835),(59875879859,80482632811)⟩,⟨(58956458514500,65734088659024),(68164868559429,76680626380847)⟩,⟨(11442219480,16923721164),(89260421615,117243342552)⟩],![⟨(256506031874,392553973966),(783809906811,1053564224354)⟩,⟨(22886601843731,25517643912239),(24490347496054,27549898150906)⟩,⟨(344069213505,508898770833),(956045507563,1255763404507)⟩],⟨(216677971450722,222685000457187),(343078668733987,354033450730251)⟩⟩,⟨![⟨(58956458514500,65734088659024),(68164868559429,76680626380847)⟩,⟨(5948667895,9137399306),(57749226073,77786468171)⟩,⟨(11442219480,16923721164),(89260421615,117243342552)⟩],![⟨(22886601843731,25517643912239),(24490347496054,27549898150906)⟩,⟨(248493100516,381695654112),(769834446887,1036943813259)⟩,⟨(344069213505,508898770833),(956045507563,1255763404507)⟩],⟨(216675475909345,222682412929322),(343057813620283,354011738366549)⟩⟩,⟨![⟨(7946668153168,8052917995789),(14040732095740,14336054974505)⟩,⟨(8969903967346,9026432463298),(15495752324799,15917653371476)⟩,⟨(10057412126240,10060944112271),(17197511636135,17779007078317)⟩],![⟨(8919557921675,9038815654244),(11716068027304,11962495557866)⟩,⟨(9473544955986,9533247406496),(12267778073740,12601791440839)⟩,⟨(10026751426724,10030272645257),(12879053647623,13314530078992)⟩],⟨(55843355460505,56703848543445),(151820718114332,155537026207380)⟩⟩]
  eps := ![![(6503/100000:ℚ),(6503/100000:ℚ),(49/2000:ℚ)],![(653/10000:ℚ),(253/10000:ℚ),(6341/100000:ℚ)],![(35521/100000:ℚ),(2699/50000:ℚ),(2583/50000:ℚ)],![(253/10000:ℚ),(6341/100000:ℚ),(653/10000:ℚ)],![(2589/50000:ℚ),(32183/100000:ℚ),(2631/50000:ℚ)],![(259/5000:ℚ),(2631/50000:ℚ),(32353/100000:ℚ)],![(8423/100000:ℚ),(8389/100000:ℚ),(331/4000:ℚ)]]

private def seamIntegratedPath80Step2 : TransverseBlockModel where
  bounds := ![![⟨(-161/240:ℚ),(-413/720:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩],![⟨(77/100:ℚ),(491/600:ℚ)⟩,⟨(-91/144:ℚ),(-259/480:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩],![⟨(119/1200:ℚ),(881/3600:ℚ)⟩,⟨(671/3600:ℚ),(781/2400:ℚ)⟩,⟨(327/200:ℚ),(173/100:ℚ)⟩],![⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(77/100:ℚ),(491/600:ℚ)⟩,⟨(-91/144:ℚ),(-259/480:ℚ)⟩],![⟨(11/75:ℚ),(169/600:ℚ)⟩,⟨(127/80:ℚ),(673/400:ℚ)⟩,⟨(671/3600:ℚ),(781/2400:ℚ)⟩],![⟨(127/80:ℚ),(673/400:ℚ)⟩,⟨(343/2400:ℚ),(667/2400:ℚ)⟩,⟨(671/3600:ℚ),(781/2400:ℚ)⟩],![⟨(11/12:ℚ),(1319/1200:ℚ)⟩,⟨(461/480:ℚ),(2743/2400:ℚ)⟩,⟨(3617/3600:ℚ),(2857/2400:ℚ)⟩]]
  powers := ![⟨![⟨(1094706936095,1243986971960),(2041391229640,2237715544252)⟩,⟨(4484368467504,4697092415132),(5614668343219,5805109324597)⟩,⟨(4484368467504,4697092415132),(5614668343219,5805109324597)⟩],![⟨(3327076289783,3780774034341),(4536249945114,4972509368809)⟩,⟨(6710050171616,7028353266383),(7503983886156,7758507567372)⟩,⟨(6710050171616,7028353266383),(7503983886156,7758507567372)⟩],⟨(10110225051640,10111210448377),(17581961221707,17670389193809)⟩⟩,⟨![⟨(3533727743498,3752668652266),(4502589581675,4715072842965)⟩,⟨(858208746348,989052796302),(1609540921834,1788734468592)⟩,⟨(4484368467504,4697092415132),(5614668343219,5805109324597)⟩],![⟨(5960073778882,6329345002977),(6723600156807,7040895895849)⟩,⟨(2947649783976,3397053774806),(4030363549712,4479072327098)⟩,⟨(6710050171616,7028353266383),(7503983886156,7758507567372)⟩],⟨(8118418036978,8133344576109),(14334450171889,14380413088264)⟩⟩,⟨![⟨(1012827644,1723341843),(36890977460,50994727886)⟩,⟨(12481640713,18368558375),(114685991303,148473593759)⟩,⟨(63196290783980,70762093466442),(78103929939336,88597912719477)⟩],![⟨(102992148121,175242726646),(615989553587,851487865774)⟩,⟨(359278838808,528731316178),(1083005814979,1402069804533)⟩,⟨(23640468267347,26470683712162),(26096404804482,29602697290080)⟩],⟨(244357765862576,251400733557305),(440446948575542,455521434368292)⟩⟩,⟨![⟨(4484368467504,4697092415132),(5614668343219,5805109324597)⟩,⟨(3533727743498,3752668652266),(4502589581675,4715072842965)⟩,⟨(858208746348,989052796302),(1609540921834,1788734468592)⟩],![⟨(6710050171616,7028353266383),(7503983886156,7758507567372)⟩,⟨(5960073778882,6329345002977),(6723600156807,7040895895849)⟩,⟨(2947649783976,3397053774806),(4030363549712,4479072327098)⟩],⟨(8118418036978,8133344576109),(14334450171889,14380413088264)⟩⟩,⟨![⟨(4808383060,7477266017),(64557560041,86398848303)⟩,⟨(56581766529481,62927526494241),(70360922259416,79305113337615)⟩,⟨(12481640713,18368558375),(114685991303,148473593759)⟩],![⟨(223530204323,347600176337),(813722265164,1089022981989)⟩,⟨(22451689862277,24969692452301),(24855435535164,28015026933623)⟩,⟨(359278838808,528731316178),(1083005814979,1402069804533)⟩],⟨(201775887479741,207238454978077),(363927506875413,375745036116667)⟩⟩,⟨![⟨(56581766529481,62927526494241),(70360922259416,79305113337615)⟩,⟨(4337403800,6785170947),(61204038119,82163649406)⟩,⟨(12481640713,18368558375),(114685991303,148473593759)⟩],![⟨(22451689862277,24969692452301),(24855435535164,28015026933623)⟩,⟨(212355786245,332196488251),(792411724213,1063776853489)⟩,⟨(359278838808,528731316178),(1083005814979,1402069804533)⟩],⟨(201772977147162,207235439280748),(363893919443897,375710049732224)⟩⟩,⟨![⟨(7072965303634,7215939721560),(14255692227617,14569106802064)⟩,⟨(8515096190038,8594563606525),(16502685458927,17017586714056)⟩,⟨(10178236315363,10189270968682),(19225216757474,20011609274101)⟩],![⟨(8417413253912,8587564627311),(11799434984327,12058848195225)⟩,⟨(9231455537028,9317608400786),(12633552525165,13027732737116)⟩,⟨(10082785171084,10093716341810),(13566669577114,14121603628865)⟩],⟨(51581049181538,52338906118478),(171883711282794,176285547439952)⟩⟩]
  eps := ![![(3577/50000:ℚ),(3577/50000:ℚ),(729/20000:ℚ)],![(1841/25000:ℚ),(3781/100000:ℚ),(7071/100000:ℚ)],![(20173/50000:ℚ),(42/625:ℚ),(6441/100000:ℚ)],![(3781/100000:ℚ),(7071/100000:ℚ),(1841/25000:ℚ)],![(6561/100000:ℚ),(8907/25000:ℚ),(3309/50000:ℚ)],![(3283/50000:ℚ),(3309/50000:ℚ),(359/1000:ℚ)],![(10231/100000:ℚ),(10093/100000:ℚ),(989/10000:ℚ)]]

private def seamIntegratedPath80Step3 : TransverseBlockModel where
  bounds := ![![⟨(-49/72:ℚ),(-7/12:ℚ)⟩,⟨(49/60:ℚ),(22/25:ℚ)⟩,⟨(49/60:ℚ),(22/25:ℚ)⟩],![⟨(113/150:ℚ),(327/400:ℚ)⟩,⟨(-301/480:ℚ),(-77/144:ℚ)⟩,⟨(49/60:ℚ),(22/25:ℚ)⟩],![⟨(131/1800:ℚ),(281/1200:ℚ)⟩,⟨(457/2400:ℚ),(1243/3600:ℚ)⟩,⟨(49/30:ℚ),(44/25:ℚ)⟩],![⟨(49/60:ℚ),(22/25:ℚ)⟩,⟨(113/150:ℚ),(327/400:ℚ)⟩,⟨(-301/480:ℚ),(-77/144:ℚ)⟩],![⟨(49/360:ℚ),(1033/3600:ℚ)⟩,⟨(157/100:ℚ),(509/300:ℚ)⟩,⟨(457/2400:ℚ),(1243/3600:ℚ)⟩],![⟨(157/100:ℚ),(509/300:ℚ)⟩,⟨(59/450:ℚ),(203/720:ℚ)⟩,⟨(457/2400:ℚ),(1243/3600:ℚ)⟩],![⟨(1601/1800:ℚ),(3973/3600:ℚ)⟩,⟨(853/900:ℚ),(4183/3600:ℚ)⟩,⟨(2419/2400:ℚ),(4411/3600:ℚ)⟩]]
  powers := ![⟨![⟨(1170439149777,1324914879182),(2161708163909,2361774550359)⟩,⟨(4466202619925,4679162320565),(6012305432351,6191701636658)⟩,⟨(4466202619925,4679162320565),(6012305432351,6191701636658)⟩],![⟨(3439657909553,3893627400041),(4667344907000,5099308316974)⟩,⟨(6696513715839,7015820222420),(7763824163676,7995482485353)⟩,⟨(6696513715839,7015820222420),(7763824163676,7995482485353)⟩],⟨(10178935221255,10180540339259),(19603187400466,19720851069914)⟩⟩,⟨![⟨(3238985427048,3457020394166),(4484368467504,4697092415132)⟩,⟨(827847549639,956050590438),(1560826132439,1737679662816)⟩,⟨(4466202619925,4679162320565),(6012305432351,6191701636658)⟩],![⟨(5707351563050,6091546626104),(6710050171616,7028353266383)⟩,⟨(2895302207679,3343677693252),(3969209400715,4418951162931)⟩,⟨(6696513715839,7015820222420),(7763824163676,7995482485353)⟩],⟨(7577357516040,7595904561251),(14981510518956,15035448914962)⟩⟩,⟨![⟨(295634548,540126476),(30953502202,43223410053)⟩,⟨(13590196437,19901856655),(145181453119,185409658730)⟩,⟨(62955053148026,70475441418642),(83305275369358,94872515948621)⟩],![⟨(55815858024,101975979025),(564494410816,788258893306)⟩,⟨(374814011498,548887925376),(1217794149206,1555231696290)⟩,⟨(23598312300384,26417283330604),(26893490240623,30627749208621)⟩],⟨(242746168796437,249727994563821),(496046044821093,513565936818303)⟩⟩,⟨![⟨(4466202619925,4679162320565),(6012305432351,6191701636658)⟩,⟨(3238985427048,3457020394166),(4484368467504,4697092415132)⟩,⟨(827847549639,956050590438),(1560826132439,1737679662816)⟩],![⟨(6696513715839,7015820222420),(7763824163676,7995482485353)⟩,⟨(5707351563050,6091546626104),(6710050171616,7028353266383)⟩,⟨(2895302207679,3343677693252),(3969209400715,4418951162931)⟩],⟨(7577357516040,7595904561251),(14981510518956,15035448914962)⟩⟩,⟨![⟨(3571876589,5650682714),(69508085488,92627902071)⟩,⟨(54277982483992,60211662214606),(72608418695261,81996285686601)⟩,⟨(13590196437,19901856655),(145181453119,185409658730)⟩],![⟨(192801002135,305009779076),(844188992618,1124983586956)⟩,⟨(22020358831591,24427628794113),(25222836420167,28484009679576)⟩,⟨(374814011498,548887925376),(1217794149206,1555231696290)⟩],⟨(187752497392792,192711961776236),(385885226763175,398623344046656)⟩⟩,⟨![⟨(54277982483992,60211662214606),(72608418695261,81996285686601)⟩,⟨(3077550594,4910753300),(64811324231,86718804198)⟩,⟨(13590196437,19901856655),(145181453119,185409658730)⟩],![⟨(22020358831591,24427628794113),(25222836420167,28484009679576)⟩,⟨(179030162463,285672951131),(815311958116,1090903154538)⟩,⟨(374814011498,548887925376),(1217794149206,1555231696290)⟩],⟨(187749534480355,192708893561049),(385837188680122,398573279062540)⟩⟩,⟨![⟨(6273254845468,6444594562797),(14473055952400,14804983778093)⟩,⟨(8077778801852,8178044256834),(17556789992312,18173465379180)⟩,⟨(10300121553961,10318819461089),(21422965519424,22447787211113)⟩],![⟨(7929672975048,8146253993917),(11883055144190,12155583397351)⟩,⟨(8992468248057,9104087288689),(13003922922904,13460680633329)⟩,⟨(10138952691566,10157358027349),(14269556479760,14952176773295)⟩],⟨(47773230692672,48442101474409),(194583797639543,199787179526199)⟩⟩]
  eps := ![![(7791/100000:ℚ),(7791/100000:ℚ),(4819/100000:ℚ)],![(4107/50000:ℚ),(1007/20000:ℚ),(7797/100000:ℚ)],![(22571/50000:ℚ),(2007/25000:ℚ),(961/12500:ℚ)],![(1007/20000:ℚ),(7797/100000:ℚ),(4107/50000:ℚ)],![(1987/25000:ℚ),(38917/100000:ℚ),(797/10000:ℚ)],![(1989/25000:ℚ),(797/10000:ℚ),(19649/50000:ℚ)],![(6027/50000:ℚ),(1473/12500:ℚ),(717/6250:ℚ)]]

private def seamIntegratedPath80Step4 : TransverseBlockModel where
  bounds := ![![⟨(-497/720:ℚ),(-427/720:ℚ)⟩,⟨(979/1200:ℚ),(179/200:ℚ)⟩,⟨(979/1200:ℚ),(179/200:ℚ)⟩],![⟨(221/300:ℚ),(49/60:ℚ)⟩,⟨(-28/45:ℚ),(-763/1440:ℚ)⟩,⟨(979/1200:ℚ),(179/200:ℚ)⟩],![⟨(167/3600:ℚ),(161/720:ℚ)⟩,⟨(7/36:ℚ),(2629/7200:ℚ)⟩,⟨(979/600:ℚ),(179/100:ℚ)⟩],![⟨(979/1200:ℚ),(179/200:ℚ)⟩,⟨(221/300:ℚ),(49/60:ℚ)⟩,⟨(-28/45:ℚ),(-763/1440:ℚ)⟩],![⟨(113/900:ℚ),(263/900:ℚ)⟩,⟨(621/400:ℚ),(2053/1200:ℚ)⟩,⟨(7/36:ℚ),(2629/7200:ℚ)⟩],![⟨(621/400:ℚ),(2053/1200:ℚ)⟩,⟨(859/7200:ℚ),(2059/7200:ℚ)⟩,⟨(7/36:ℚ),(2629/7200:ℚ)⟩],![⟨(194/225:ℚ),(3989/3600:ℚ)⟩,⟨(6733/7200:ℚ),(8503/7200:ℚ)⟩,⟨(91/90:ℚ),(9073/7200:ℚ)⟩]]
  powers := ![⟨![⟨(1250027613465,1409638230794),(2287257663399,2490804238854)⟩,⟨(4448091927446,4661282469507),(6430661958393,6596846556232)⟩,⟨(4448091927446,4661282469507),(6430661958393,6596846556232)⟩],![⟨(3554093505811,4007900327667),(4800288138110,5227473158556)⟩,⟨(6682990789754,7003296766404),(8028041519794,8235506452648)⟩,⟨(6682990789754,7003296766404),(8028041519794,8235506452648)⟩],⟨(10254790131665,10257084243147),(21818039099200,21969895592715)⟩⟩,⟨![⟨(2963047785608,3178822813190),(4466202619925,4679162320565)⟩,⟨(798297818573,923863207783),(1513223788338,1687701711756)⟩,⟨(4448091927446,4661282469507),(6430661958393,6596846556232)⟩],![⟨(5460049972457,5857661661043),(6696513715839,7015820222420)⟩,⟨(2843418932639,3290664304791),(3908518075749,4359178528448)⟩,⟨(6682990789754,7003296766404),(8028041519794,8235506452648)⟩],⟨(7082002910186,7103568363059),(15681857389039,15744711326603)⟩⟩,⟨![⟨(49241082,99782044),(25762241720,36358015757)⟩,⟨(14770875791,21526988173),(181377410358,228674551663)⟩,⟨(62714491505470,70189659703063),(88756233937812,101474066158559)⟩],![⟨(22882299271,46368649612),(515224956930,727132262163)⟩,⟨(390674592393,569366870814),(1360401235106,1715148219958)⟩,⟨(23556188583302,26363936322740),(27700831415314,31670068399414)⟩],⟨(241147207779777,248068468586622),(557586609768367,577880596317266)⟩⟩,⟨![⟨(4448091927446,4661282469507),(6430661958393,6596846556232)⟩,⟨(2963047785608,3178822813190),(4466202619925,4679162320565)⟩,⟨(798297818573,923863207783),(1513223788338,1687701711756)⟩],![⟨(6682990789754,7003296766404),(8028041519794,8235506452648)⟩,⟨(5460049972457,5857661661043),(6696513715839,7015820222420)⟩,⟨(2843418932639,3290664304791),(3908518075749,4359178528448)⟩],⟨(7082002910186,7103568363059),(15681857389039,15744711326603)⟩⟩,⟨![⟨(2590401108,4174791137),(74737521508,99180123889)⟩,⟨(52043744149639,57584526911148),(74908118261579,84755259754990)⟩,⟨(14770875791,21526988173),(181377410358,228674551663)⟩],![⟨(164321787065,264827380371),(875209883371,1161443715376)⟩,⟨(21592618689252,23891454243154),(25592545307906,28956845742521)⟩,⟨(390674592393,569366870814),(1360401235106,1715148219958)⟩],⟨(174564743498743,179059877039749),(409004911334510,422724839335515)⟩⟩,⟨![⟨(52043744149639,57584526911148),(74908118261579,84755259754990)⟩,⟨(2114021773,3447287487),(68575490669,91456470750)⟩,⟨(14770875791,21526988173),(181377410358,228674551663)⟩],![⟨(21592618689252,23891454243154),(25592545307906,28956845742521)⟩,⟨(148521087806,242189978111),(838535055666,1118321663341)⟩,⟨(390674592393,569366870814),(1360401235106,1715148219958)⟩],⟨(174561974793680,179057011789953),(408940557335543,422657735312345)⟩⟩,⟨![⟨(5543249966415,5735510039864),(14692840303821,15043708565666)⟩,⟨(7657499018023,7776522674526),(18659448773193,19387148501809)⟩,⟨(10423073752746,10449597291992),(23799566913844,25099512679069)⟩],![⟨(7456345773987,7714958969287),(11966928251584,12252701133371)⟩,⟨(8756583911093,8892691096105),(13378870333639,13900632815979)⟩,⟨(10195253882048,10221197689305),(14987604537127,15806235948339)⟩],⟨(44375197983161,44966985444239),(220231889720917,226370184756457)⟩⟩]
  eps := ![![(4207/50000:ℚ),(4207/50000:ℚ),(2987/50000:ℚ)],![(4541/50000:ℚ),(629/10000:ℚ),(8519/100000:ℚ)],![(12467/25000:ℚ),(9323/100000:ℚ),(8911/100000:ℚ)],![(629/10000:ℚ),(8519/100000:ℚ),(4541/50000:ℚ)],![(9339/100000:ℚ),(21027/50000:ℚ),(4659/50000:ℚ)],![(187/2000:ℚ),(4659/50000:ℚ),(5319/12500:ℚ)],![(1389/10000:ℚ),(13461/100000:ℚ),(13021/100000:ℚ)]]

private def seamIntegratedPath80Step5 : TransverseBlockModel where
  bounds := ![![⟨(-7/10:ℚ),(-217/360:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(18/25:ℚ),(979/1200:ℚ)⟩,⟨(-889/1440:ℚ),(-21/40:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(1/50:ℚ),(767/3600:ℚ)⟩,⟨(1429/7200:ℚ),(77/200:ℚ)⟩,⟨(163/100:ℚ),(91/50:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(18/25:ℚ),(979/1200:ℚ)⟩,⟨(-889/1440:ℚ),(-21/40:ℚ)⟩],![⟨(23/200:ℚ),(119/400:ℚ)⟩,⟨(307/200:ℚ),(69/40:ℚ)⟩,⟨(1429/7200:ℚ),(77/200:ℚ)⟩],![⟨(307/200:ℚ),(69/40:ℚ)⟩,⟨(43/400:ℚ),(29/100:ℚ)⟩,⟨(1429/7200:ℚ),(77/200:ℚ)⟩],![⟨(167/200:ℚ),(89/80:ℚ)⟩,⟨(369/400:ℚ),(6/5:ℚ)⟩,⟨(7303/7200:ℚ),(259/200:ℚ)⟩]]
  powers := ![⟨![⟨(1333600616734,1498268414321),(2418188765938,2624929538545)⟩,⟨(4430036278687,4643452772273),(6870443008811,7021101011446)⟩,⟨(4430036278687,4643452772273),(6870443008811,7021101011446)⟩],![⟨(3670382465732,4123586962898),(4935079114160,5356999058254)⟩,⟨(6669481393636,6990782900782),(8296634475077,8478566612059)⟩,⟨(6669481393636,6990782900782),(8296634475077,8478566612059)⟩],⟨(10338080013680,10341136447780),(24241463203746,24433056061897)⟩⟩,⟨![⟨(2705100071017,2917405931604),(4448091927446,4661282469507)⟩,⟨(769545012035,892477729600),(1466716879818,1638786049518)⟩,⟨(4430036278687,4643452772273),(6870443008811,7021101011446)⟩],![⟨(5218171433290,5627712059419),(6682990789754,7003296766404)⟩,⟨(2792000043667,3238014438454),(3848289646855,4299755102395)⟩,⟨(6669481393636,6990782900782),(8296634475077,8478566612059)⟩],⟨(6628662849763,6652724998237),(16438925070269,16511733162568)⟩⟩,⟨![⟨(1730211,4254638),(21252087505,30328311842)⟩,⟨(16026730526,23247379024),(223941046531,278918766347)⟩,⟨(62474604649644,69904746562160),(94464298746530,108413689434378)⟩],![⟨(4325530626,10636591795),(468183246804,668132365995)⟩,⟨(406860445285,590166469973),(1510818327085,1881725527713)⟩,⟨(23514097124333,26310642689662),(28518385082275,32729649026199)⟩],⟨(239559024566655,246420225490627),(625590340874415,649023083061892)⟩⟩,⟨![⟨(4430036278687,4643452772273),(6870443008811,7021101011446)⟩,⟨(2705100071017,2917405931604),(4448091927446,4661282469507)⟩,⟨(769545012035,892477729600),(1466716879818,1638786049518)⟩],![⟨(6669481393636,6990782900782),(8296634475077,8478566612059)⟩,⟨(5218171433290,5627712059419),(6682990789754,7003296766404)⟩,⟨(2792000043667,3238014438454),(3848289646855,4299755102395)⟩],⟨(6628662849763,6652724998237),(16438925070269,16511733162568)⟩⟩,⟨![⟨(1826322225,3003425761),(80256116490,106065987022)⟩,⟨(49877700638822,55044173065593),(77260786129780,87583161042086)⟩,⟨(16026730526,23247379024),(223941046531,278918766347)⟩],![⟨(138096198618,227102136859),(906784735446,1198401096202)⟩,⟨(21168479512279,23361170119829),(25964557405512,29433534481694)⟩,⟨(406860445285,590166469973),(1510818327085,1881725527713)⟩],⟨(162171251046478,166238368897701),(433341975775033,448108495834280)⟩⟩,⟨![⟨(49877700638822,55044173065593),(77260786129780,87583161042086)⟩,⟨(1396386647,2332285656),(72501005815,96381236156)⟩,⟨(16026730526,23247379024),(223941046531,278918766347)⟩],![⟨(21168479512279,23361170119829),(25964557405512,29433534481694)⟩,⟨(120833890634,201820283753),(862080925279,1146031345477)⟩,⟨(406860445285,590166469973),(1510818327085,1881725527713)⟩],⟨(162168828923874,166235863956278),(433259284758403,448022226894577)⟩⟩,⟨![⟨(4878790533011,5085390214997),(14915062367139,15285303917477)⟩,⟨(7253809932636,7389650620375),(19812061739148,20660525294255)⟩,⟨(10547098836498,10581612187852),(26364019947581,27979095993668)⟩],![⟨(6997440615313,7293757703749),(12051054052479,12350201372536)⟩,⟨(8523803359418,8683426967046),(13758376207741,14347587009900)⟩,⟨(10251688636828,10285235315150),(15720707769759,16683767978217)⟩],⟨(41346425826651,41871496289651),(249169604487711,256395708307431)⟩⟩]
  eps := ![![(4511/50000:ℚ),(4511/50000:ℚ),(711/10000:ℚ)],![(9967/100000:ℚ),(7547/100000:ℚ),(9237/100000:ℚ)],![(27241/50000:ℚ),(2651/25000:ℚ),(2527/25000:ℚ)],![(7547/100000:ℚ),(9237/100000:ℚ),(9967/100000:ℚ)],![(5367/50000:ℚ),(45049/100000:ℚ),(5331/50000:ℚ)],![(43/400:ℚ),(5331/50000:ℚ),(9133/20000:ℚ)],![(15741/100000:ℚ),(15123/100000:ℚ),(14539/100000:ℚ)]]

private def seamIntegratedPath80 : Fin 6 → TransverseBlockModel := ![seamIntegratedPath80Step0,seamIntegratedPath80Step1,seamIntegratedPath80Step2,seamIntegratedPath80Step3,seamIntegratedPath80Step4,seamIntegratedPath80Step5]

private theorem seamIntegratedPath80Step0_valid :
    seamIntegratedPath80Step0.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath80Step1_valid :
    seamIntegratedPath80Step1.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath80Step2_valid :
    seamIntegratedPath80Step2.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath80Step3_valid :
    seamIntegratedPath80Step3.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath80Step4_valid :
    seamIntegratedPath80Step4.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath80Step5_valid :
    seamIntegratedPath80Step5.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath80_valid : ∀ i,(seamIntegratedPath80 i).Valid seamIntegratedP seamIntegratedKRange := by
  intro i
  fin_cases i
  · exact seamIntegratedPath80Step0_valid
  · exact seamIntegratedPath80Step1_valid
  · exact seamIntegratedPath80Step2_valid
  · exact seamIntegratedPath80Step3_valid
  · exact seamIntegratedPath80Step4_valid
  · exact seamIntegratedPath80Step5_valid

def seamIntegratedSpatialBox80 : Fin 3 → Fin 3 → RatInterval := ![![⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(-49/80:ℚ),(-21/40:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(-49/80:ℚ),(-21/40:ℚ)⟩]]

theorem seamIntegratedPath80_geometry :
    ∀ (i : Fin 6) (k : Fin 7) (j : Fin 3),
      (seamIntegratedPath80 i).bounds k j = transverseCoupledPathBlocks seamIntegratedSpatialBox80 seamIntegratedMean (transverseMeshInterval i) k j := by
  decide +kernel

def seamIntegratedCell80KRange : TransverseTaylorCell 6 where
  path := seamIntegratedPath80
  rounded := ![![218928672643,103486280236,75323181564,49970688518,65590108186,10192073166,19119847702],![103486280236,212831766358,31271189540,-17033119451,41689266794,23855637441,-34748921735],![75323181564,31271189540,231853807232,8259271003,117721948093,124298085855,236025117747],![49970688518,-17033119451,8259271003,326366564662,166064441778,221537824511,279769930727],![65590108186,41689266794,117721948093,166064441778,337977000887,56362147858,327877433290],![10192073166,23855637441,124298085855,221537824511,56362147858,331222996126,288358298960],![19119847702,-34748921735,236025117747,279769930727,327877433290,288358298960,554794622858]]

private theorem seamIntegratedCell80KRange_round0 : ∀ (b : Fin 7), 0≤b →
    |transverseScale*seamIntegratedCell80KRange.matrix seamIntegratedKRange 0 b-(seamIntegratedCell80KRange.rounded 0 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell80KRange_round1 : ∀ (b : Fin 7), 1≤b →
    |transverseScale*seamIntegratedCell80KRange.matrix seamIntegratedKRange 1 b-(seamIntegratedCell80KRange.rounded 1 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell80KRange_round2 : ∀ (b : Fin 7), 2≤b →
    |transverseScale*seamIntegratedCell80KRange.matrix seamIntegratedKRange 2 b-(seamIntegratedCell80KRange.rounded 2 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell80KRange_round3 : ∀ (b : Fin 7), 3≤b →
    |transverseScale*seamIntegratedCell80KRange.matrix seamIntegratedKRange 3 b-(seamIntegratedCell80KRange.rounded 3 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell80KRange_round4 : ∀ (b : Fin 7), 4≤b →
    |transverseScale*seamIntegratedCell80KRange.matrix seamIntegratedKRange 4 b-(seamIntegratedCell80KRange.rounded 4 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell80KRange_round5 : ∀ (b : Fin 7), 5≤b →
    |transverseScale*seamIntegratedCell80KRange.matrix seamIntegratedKRange 5 b-(seamIntegratedCell80KRange.rounded 5 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell80KRange_round6 : ∀ (b : Fin 7), 6≤b →
    |transverseScale*seamIntegratedCell80KRange.matrix seamIntegratedKRange 6 b-(seamIntegratedCell80KRange.rounded 6 b:ℚ)|≤1 := by
  decide +kernel

theorem seamIntegratedCell80KRange_valid : seamIntegratedCell80KRange.Valid seamIntegratedP seamIntegratedKRange := by
  refine TransverseTaylorCell.valid_of_upper_rounding seamIntegratedPath80_valid ?_ ?_ ?_
  · decide +kernel
  · intro a
    fin_cases a
    · exact seamIntegratedCell80KRange_round0
    · exact seamIntegratedCell80KRange_round1
    · exact seamIntegratedCell80KRange_round2
    · exact seamIntegratedCell80KRange_round3
    · exact seamIntegratedCell80KRange_round4
    · exact seamIntegratedCell80KRange_round5
    · exact seamIntegratedCell80KRange_round6
  · decide +kernel


theorem seamIntegratedCell80K0_growth {p : ℝ} (hp : seamIntegratedP.Contains p) {Y : Triple}
    (hY : ∀ i j,(seamIntegratedSpatialBox80 i j).Contains (Y i j))
    (hM : seamIntegratedMean.Contains (averageOffDiagonal Y))
    (hBox : ClosedCyclicBox ((((21/40:ℚ)):ℚ):ℝ) ((((7/10:ℚ)):ℚ):ℝ) ((((18/25:ℚ)):ℚ):ℝ) ((((91/100:ℚ)):ℚ):ℝ) Y) :
    tripleDeficit p ((((17111/12500:ℚ)):ℚ):ℝ) (orbitAverage Y)≤tripleDeficit p ((((17111/12500:ℚ)):ℚ):ℝ) Y := by
  have hp₂ : 2<p := (by norm_num [seamIntegratedP] : (2:ℝ)<seamIntegratedP.lo).trans_le hp.1
  apply TransverseTaylorCell.sound (c:=seamIntegratedCell80KRange) (P:=seamIntegratedP) (K:=seamIntegratedKRange)
    (by norm_num) seamIntegratedCell80KRange_valid hp (by norm_num [seamIntegratedKRange,RatInterval.Contains]) hp₂
    (by norm_num) (by norm_num) (by norm_num) hBox
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro i t ht r j
    change ((seamIntegratedPath80 i).bounds r j).Contains _
    rw [seamIntegratedPath80_geometry]
    have ht' : (transverseMeshInterval i).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(i.val:ℝ)/((6:ℕ):ℝ) := by positivity
    have right : ((i.val+1:ℕ):ℝ)/((6:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact transverseCoupledPathBlocks_contains hY hM ht' (left.trans ht.1) (ht.2.trans right) r j


theorem seamIntegratedCell80K1_growth {p : ℝ} (hp : seamIntegratedP.Contains p) {Y : Triple}
    (hY : ∀ i j,(seamIntegratedSpatialBox80 i j).Contains (Y i j))
    (hM : seamIntegratedMean.Contains (averageOffDiagonal Y))
    (hBox : ClosedCyclicBox ((((21/40:ℚ)):ℚ):ℝ) ((((7/10:ℚ)):ℚ):ℝ) ((((18/25:ℚ)):ℚ):ℝ) ((((91/100:ℚ)):ℚ):ℝ) Y) :
    tripleDeficit p ((((147/100:ℚ)):ℚ):ℝ) (orbitAverage Y)≤tripleDeficit p ((((147/100:ℚ)):ℚ):ℝ) Y := by
  have hp₂ : 2<p := (by norm_num [seamIntegratedP] : (2:ℝ)<seamIntegratedP.lo).trans_le hp.1
  apply TransverseTaylorCell.sound (c:=seamIntegratedCell80KRange) (P:=seamIntegratedP) (K:=seamIntegratedKRange)
    (by norm_num) seamIntegratedCell80KRange_valid hp (by norm_num [seamIntegratedKRange,RatInterval.Contains]) hp₂
    (by norm_num) (by norm_num) (by norm_num) hBox
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro i t ht r j
    change ((seamIntegratedPath80 i).bounds r j).Contains _
    rw [seamIntegratedPath80_geometry]
    have ht' : (transverseMeshInterval i).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(i.val:ℝ)/((6:ℕ):ℝ) := by positivity
    have right : ((i.val+1:ℕ):ℝ)/((6:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact transverseCoupledPathBlocks_contains hY hM ht' (left.trans ht.1) (ht.2.trans right) r j


private theorem seed80_matches :
    ∀ a b,seamIntegratedSpatialBox80 a b=(transverseMeanContractBox (seedBox 80) seamIntegratedMean) a b := by
  decide +kernel

theorem seed80_growth : SeedGrowth 80 := by
  intro p hp Y hY hM hBox j
  have hLeaf (a b : Fin 3) : (seamIntegratedSpatialBox80 a b).Contains (Y a b) := by
    rw [seed80_matches]
    exact transverseMeanContractBox_contains hY hM a b
  fin_cases j
  · exact seamIntegratedCell80K0_growth hp hLeaf hM hBox
  · exact seamIntegratedCell80K1_growth hp hLeaf hM hBox

private def seamIntegratedPath81Step0 : TransverseBlockModel where
  bounds := ![![⟨(-49/72:ℚ),(-7/12:ℚ)⟩,⟨(491/600:ℚ),(17/20:ℚ)⟩,⟨(491/600:ℚ),(17/20:ℚ)⟩],![⟨(59/75:ℚ),(41/50:ℚ)⟩,⟨(-161/240:ℚ),(-203/360:ℚ)⟩,⟨(491/600:ℚ),(17/20:ℚ)⟩],![⟨(191/1800:ℚ),(71/300:ℚ)⟩,⟨(179/1200:ℚ),(103/360:ℚ)⟩,⟨(491/300:ℚ),(1007/600:ℚ)⟩],![⟨(491/600:ℚ),(17/20:ℚ)⟩,⟨(491/600:ℚ),(17/20:ℚ)⟩,⟨(-49/72:ℚ),(-7/12:ℚ)⟩],![⟨(31/225:ℚ),(37/144:ℚ)⟩,⟨(491/300:ℚ),(1007/600:ℚ)⟩,⟨(31/225:ℚ),(37/144:ℚ)⟩],![⟨(321/200:ℚ),(247/150:ℚ)⟩,⟨(179/1200:ℚ),(103/360:ℚ)⟩,⟨(31/225:ℚ),(37/144:ℚ)⟩],![⟨(208/225:ℚ),(317/300:ℚ)⟩,⟨(1163/1200:ℚ),(1003/900:ℚ)⟩,⟨(1721/1800:ℚ),(3907/3600:ℚ)⟩]]
  powers := ![⟨![⟨(1170439149777,1324914879182),(2161708163909,2361774550359)⟩,⟨(4502589581675,4715072842965),(5237057284166,5436519766726)⟩,⟨(4502589581675,4715072842965),(5237057284166,5436519766726)⟩],![⟨(3439657909553,3893627400041),(4667344907000,5099308316974)⟩,⟨(6723600156807,7040895895849),(7248522192617,7524594832838)⟩,⟨(6723600156807,7040895895849),(7248522192617,7524594832838)⟩],⟨(10306362200265,10309127620071),(16254649075325,16325004766539)⟩⟩,⟨![⟨(3848107341690,4066448775659),(4539198056317,4751185057787)⟩,⟨(1022704761270,1166744505339),(2041391229640,2237715544252)⟩,⟨(4502589581675,4715072842965),(5237057284166,5436519766726)⟩],![⟨(6218214247920,6571035438977),(6750740714333,7066009901526)⟩,⟨(3216349269838,3669346208155),(4536249945114,4972509368809)⟩,⟨(6723600156807,7040895895849),(7248522192617,7524594832838)⟩],⟨(8930082167271,8938991606029),(14570436305695,14619278075861)⟩⟩,⟨![⟨(1325953307,2221279627),(32289820747,44979446049)⟩,⟨(5142966600,7966529957),(68708141481,91623149167)⟩,⟨(63438205620925,71049617605770),(69709717962957,78526332802706)⟩],![⟨(117762361774,197279295682),(576489559096,803045059365)⟩,⟨(231137352341,358035115505),(839341609588,1119272328388)⟩,⟨(23682656475969,26524137466327),(24747816394142,27877824256002)⟩],⟨(245933845940651,253036702965319),(357000034045362,368529638053424)⟩⟩,⟨![⟨(4502589581675,4715072842965),(5237057284166,5436519766726)⟩,⟨(4502589581675,4715072842965),(5237057284166,5436519766726)⟩,⟨(1170439149777,1324914879182),(2161708163909,2361774550359)⟩],![⟨(6723600156807,7040895895849),(7248522192617,7524594832838)⟩,⟨(6723600156807,7040895895849),(7248522192617,7524594832838)⟩,⟨(3439657909553,3893627400041),(4667344907000,5099308316974)⟩],⟨(10306362200265,10309127620071),(16254649075325,16325004766539)⟩⟩,⟨![⟨(3749152613,5914552744),(44787842595,61220534911)⟩,⟨(63438205620925,71049617605770),(69709717962957,78526332802706)⟩,⟨(3749152613,5914552744),(44787842595,61220534911)⟩],![⟨(197503487119,311575684300),(678393501889,927296575525)⟩,⟨(23682656475969,26524137466327),(24747816394142,27877824256002)⟩,⟨(197503487119,311575684300),(678393501889,927296575525)⟩],⟨(245940762430919,253043882480561),(356888640105661,368413624373346)⟩⟩,⟨![⟨(58956458514500,65734088659024),(64903983604941,72793175106459)⟩,⟨(5142966600,7966529957),(68708141481,91623149167)⟩,⟨(3749152613,5914552744),(44787842595,61220534911)⟩],![⟨(22886601843731,25517643912239),(23936462343443,26845980755223)⟩,⟨(231137352341,358035115505),(839341609588,1119272328388)⟩,⟨(197503487119,311575684300),(678393501889,927296575525)⟩],⟨(216621354960177,222626297129101),(313234384751465,322974784372604)⟩⟩,⟨![⟨(7314853810889,7448229726920),(12296104010296,12452979404686)⟩,⟨(8828072789233,8891893604984),(15013055442434,15391910374623)⟩,⟨(8364178520529,8450966294599),(13591845030541,13850097274322)⟩],![⟨(8559413696752,8715482385478),(11012641790908,11153142596919)⟩,⟨(9398725548564,9466671786191),(12087938486009,12392977998651)⟩,⟨(9149693858149,9244632238699),(11539755129372,11759016579760)⟩],⟨(47290382162936,47948161952612),(118798783938567,121441668668472)⟩⟩]
  eps := ![![(321/5000:ℚ),(321/5000:ℚ),(49/2000:ℚ)],![(3609/50000:ℚ),(1281/50000:ℚ),(873/12500:ℚ)],![(41959/100000:ℚ),(2419/50000:ℚ),(1243/25000:ℚ)],![(49/2000:ℚ),(321/5000:ℚ),(321/5000:ℚ)],![(4501/100000:ℚ),(1479/4000:ℚ),(4501/100000:ℚ)],![(1013/20000:ℚ),(917/20000:ℚ),(37769/100000:ℚ)],![(3941/50000:ℚ),(7503/100000:ℚ),(3841/50000:ℚ)]]

private def seamIntegratedPath81Step1 : TransverseBlockModel where
  bounds := ![![⟨(-497/720:ℚ),(-427/720:ℚ)⟩,⟨(49/60:ℚ),(22/25:ℚ)⟩,⟨(49/60:ℚ),(22/25:ℚ)⟩],![⟨(113/150:ℚ),(491/600:ℚ)⟩,⟨(-469/720:ℚ),(-49/90:ℚ)⟩,⟨(49/60:ℚ),(22/25:ℚ)⟩],![⟨(227/3600:ℚ),(811/3600:ℚ)⟩,⟨(601/3600:ℚ),(151/450:ℚ)⟩,⟨(49/30:ℚ),(103/60:ℚ)⟩],![⟨(49/60:ℚ),(22/25:ℚ)⟩,⟨(49/60:ℚ),(22/25:ℚ)⟩,⟨(-497/720:ℚ),(-427/720:ℚ)⟩],![⟨(91/720:ℚ),(499/1800:ℚ)⟩,⟨(49/30:ℚ),(103/60:ℚ)⟩,⟨(91/720:ℚ),(499/1800:ℚ)⟩],![⟨(157/100:ℚ),(124/75:ℚ)⟩,⟨(601/3600:ℚ),(151/450:ℚ)⟩,⟨(91/720:ℚ),(499/1800:ℚ)⟩],![⟨(3167/3600:ℚ),(3793/3600:ℚ)⟩,⟨(3547/3600:ℚ),(211/180:ℚ)⟩,⟨(679/720:ℚ),(401/360:ℚ)⟩]]
  powers := ![⟨![⟨(1250027613465,1409638230794),(2287257663399,2490804238854)⟩,⟨(4466202619925,4679162320565),(6012305432351,6191701636658)⟩,⟨(4466202619925,4679162320565),(6012305432351,6191701636658)⟩],![⟨(3554093505811,4007900327667),(4800288138110,5227473158556)⟩,⟨(6696513715839,7015820222420),(7763824163676,7995482485353)⟩,⟨(6696513715839,7015820222420),(7763824163676,7995482485353)⟩],⟨(10318328775127,10321203886790),(19901477314908,20023619674094)⟩⟩,⟨![⟨(3238985427048,3457020394166),(4502589581675,4715072842965)⟩,⟨(889396079946,1022882832497),(1815869266199,2004016525869)⟩,⟨(4466202619925,4679162320565),(6012305432351,6191701636658)⟩],![⟨(5707351563050,6091546626104),(6723600156807,7040895895849)⟩,⟨(3000461577497,3450791729788),(4279606964862,4723028932448)⟩,⟨(6696513715839,7015820222420),(7763824163676,7995482485353)⟩],⟨(7673193483222,7691123222649),(15571063474186,15632487902024)⟩⟩,⟨![⟨(167070185,315473285),(26534997233,37384693587)⟩,⟨(8050751942,12151919732),(129581333653,166577609622)⟩,⟨(62955053148026,70475441418642),(75870405235825,85911277650485)⟩],![⟨(42019632105,79344325713),(522856293415,736643088598)⟩,⟨(288863389583,436014517424),(1150836369673,1479407304425)⟩,⟨(23598312300384,26417283330604),(25745448095858,29152662790250)⟩],⟨(242708296269441,249688686386496),(417643148526858,431733058395311)⟩⟩,⟨![⟨(4466202619925,4679162320565),(6012305432351,6191701636658)⟩,⟨(4466202619925,4679162320565),(6012305432351,6191701636658)⟩,⟨(1250027613465,1409638230794),(2287257663399,2490804238854)⟩],![⟨(6696513715839,7015820222420),(7763824163676,7995482485353)⟩,⟨(6696513715839,7015820222420),(7763824163676,7995482485353)⟩,⟨(3554093505811,4007900327667),(4800288138110,5227473158556)⟩],⟨(10318328775127,10321203886790),(19901477314908,20023619674094)⟩⟩,⟨![⟨(2659508639,4279651054),(60597624727,81396391495)⟩,⟨(62955053148026,70475441418642),(75870405235825,85911277650485)⟩,⟨(2659508639,4279651054),(60597624727,81396391495)⟩],![⟨(166488259778,267911013815),(788496046683,1059129515300)⟩,⟨(23598312300384,26417283330604),(25745448095858,29152662790250)⟩,⟨(166488259778,267911013815),(788496046683,1059129515300)⟩],⟨(242688927988480,249668583924771),(417297123826918,431372181130320)⟩⟩,⟨![⟨(54277982483992,60211662214606),(65894866375348,73973212337410)⟩,⟨(8050751942,12151919732),(129581333653,166577609622)⟩,⟨(2659508639,4279651054),(60597624727,81396391495)⟩],![⟨(22020358831591,24427628794113),(24106310052115,27061610262614)⟩,⟨(288863389583,436014517424),(1150836369673,1479407304425)⟩,⟨(166488259778,267911013815),(788496046683,1059129515300)⟩],⟨(187713827797351,192671917886254),(322786239552447,332912561688640)⟩⟩,⟨![⟨(6004755645895,6184375624867),(12163296185126,12310275173820)⟩,⟨(9426784456852,9458996807574),(18146267690741,18821732715367)⟩,⟨(7918781610050,8026288976972),(14985009390906,15361394763351)⟩],![⟨(7758972524103,7991066311728),(10956973174545,11089375182342)⟩,⟨(9710603055780,9743785245612),(13205882014779,13697449293096)⟩,⟨(8903972502771,9024855068556),(12077395147178,12380748635458)⟩],⟨(43488487695006,44060542526116),(143486697930724,146925236615239)⟩⟩]
  eps := ![![(3871/50000:ℚ),(3871/50000:ℚ),(4819/100000:ℚ)],![(1789/20000:ℚ),(5067/100000:ℚ),(8467/100000:ℚ)],![(50321/100000:ℚ),(69/1000:ℚ),(3469/50000:ℚ)],![(4819/100000:ℚ),(3871/50000:ℚ),(3871/50000:ℚ)],![(6519/100000:ℚ),(4577/10000:ℚ),(6519/100000:ℚ)],![(7197/100000:ℚ),(3383/50000:ℚ),(861/2000:ℚ)],![(509/5000:ℚ),(4987/50000:ℚ),(4901/50000:ℚ)]]

private def seamIntegratedPath81Step2 : TransverseBlockModel where
  bounds := ![![⟨(-7/10:ℚ),(-217/360:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(18/25:ℚ),(49/60:ℚ)⟩,⟨(-91/144:ℚ),(-21/40:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(1/50:ℚ),(77/360:ℚ)⟩,⟨(133/720:ℚ),(77/200:ℚ)⟩,⟨(163/100:ℚ),(351/200:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-7/10:ℚ),(-217/360:ℚ)⟩],![⟨(23/200:ℚ),(119/400:ℚ)⟩,⟨(163/100:ℚ),(351/200:ℚ)⟩,⟨(23/200:ℚ),(119/400:ℚ)⟩],![⟨(307/200:ℚ),(83/50:ℚ)⟩,⟨(133/720:ℚ),(77/200:ℚ)⟩,⟨(23/200:ℚ),(119/400:ℚ)⟩],![⟨(167/200:ℚ),(1891/1800:ℚ)⟩,⟨(721/720:ℚ),(123/100:ℚ)⟩,⟨(93/100:ℚ),(457/400:ℚ)⟩]]
  powers := ![⟨![⟨(1333600616734,1498268414321),(2418188765938,2624929538545)⟩,⟨(4430036278687,4643452772273),(6870443008811,7021101011446)⟩,⟨(4430036278687,4643452772273),(6870443008811,7021101011446)⟩],![⟨(3670382465732,4123586962898),(4935079114160,5356999058254)⟩,⟨(6669481393636,6990782900782),(8296634475077,8478566612059)⟩,⟨(6669481393636,6990782900782),(8296634475077,8478566612059)⟩],⟨(10338080013680,10341136447780),(24241463203746,24433056061897)⟩⟩,⟨![⟨(2705100071017,2917405931604),(4466202619925,4679162320565)⟩,⟨(769545012035,892477729600),(1609540921834,1788734468592)⟩,⟨(4430036278687,4643452772273),(6870443008811,7021101011446)⟩],![⟨(5218171433290,5627712059419),(6696513715839,7015820222420)⟩,⟨(2792000043667,3238014438454),(4030363549712,4479072327098)⟩,⟨(6669481393636,6990782900782),(8296634475077,8478566612059)⟩],⟨(6628662849763,6652724998237),(16799568180894,16877229485775)⟩⟩,⟨![⟨(1730211,4254638),(21584854878,30775551307)⟩,⟨(12043319145,17760156649),(223941046531,278918766347)⟩,⟨(62474604649644,69904746562160),(82421251188385,93804341869379)⟩],![⟨(4325530626,10636591795),(471816021656,672712337534)⟩,⟨(352945708941,520485341518),(1510818327085,1881725527713)⟩,⟨(23514097124333,26310642689662),(26759929282516,30455707946975)⟩],⟨(239532556348269,246392757152221),(487155516679920,504280313763136)⟩⟩,⟨![⟨(4430036278687,4643452772273),(6870443008811,7021101011446)⟩,⟨(4430036278687,4643452772273),(6870443008811,7021101011446)⟩,⟨(1333600616734,1498268414321),(2418188765938,2624929538545)⟩],![⟨(6669481393636,6990782900782),(8296634475077,8478566612059)⟩,⟨(6669481393636,6990782900782),(8296634475077,8478566612059)⟩,⟨(3670382465732,4123586962898),(4935079114160,5356999058254)⟩],⟨(10338080013680,10341136447780),(24241463203746,24433056061897)⟩⟩,⟨![⟨(1826322225,3003425761),(80256116490,106065987022)⟩,⟨(62474604649644,69904746562160),(82421251188385,93804341869379)⟩,⟨(1826322225,3003425761),(80256116490,106065987022)⟩],![⟨(138096198618,227102136859),(906784735446,1198401096202)⟩,⟨(23514097124333,26310642689662),(26759929282516,30455707946975)⟩,⟨(138096198618,227102136859),(906784735446,1198401096202)⟩],⟨(239476796133323,246334890087126),(486280507888204,503366500588697)⟩⟩,⟨![⟨(49877700638822,55044173065593),(66896797890844,75167514562414)⟩,⟨(12043319145,17760156649),(223941046531,278918766347)⟩,⟨(1826322225,3003425761),(80256116490,106065987022)⟩],![⟨(21168479512279,23361170119829),(24276672191480,27278093541304)⟩,⟨(352945708941,520485341518),(1510818327085,1881725527713)⟩,⟨(138096198618,227102136859),(906784735446,1198401096202)⟩],⟨(162148810338405,166215160894827),(332887878726294,343425180053994)⟩⟩,⟨![⟨(4878790533011,5085390214997),(12031543318341,12168798911867)⟩,⟨(10052182878637,10055392276967),(21734225459786,22794094451926)⟩,⟨(7491385313580,7617475342085),(16480135675635,16992908182164)⟩],![⟨(6997440615313,7293757703749),(10901425509245,11025788742536)⟩,⟨(10024318213233,10027518715106),(14365936585224,15066491144112)⟩,⟨(8661562392855,8807348065770),(12625493577185,13018330512218)⟩],⟨(40536624348673,41044192352925),(173953171856684,178426989720794)⟩⟩]
  eps := ![![(4511/50000:ℚ),(4511/50000:ℚ),(711/10000:ℚ)],![(2153/20000:ℚ),(3789/50000:ℚ),(311/3125:ℚ)],![(5761/10000:ℚ),(4469/50000:ℚ),(221/2500:ℚ)],![(711/10000:ℚ),(4511/50000:ℚ),(4511/50000:ℚ)],![(4247/50000:ℚ),(27093/50000:ℚ),(4247/50000:ℚ)],![(9333/100000:ℚ),(8979/100000:ℚ),(23713/50000:ℚ)],![(12443/100000:ℚ),(12483/100000:ℚ),(1479/12500:ℚ)]]

private def seamIntegratedPath81 : Fin 3 → TransverseBlockModel := ![seamIntegratedPath81Step0,seamIntegratedPath81Step1,seamIntegratedPath81Step2]

private theorem seamIntegratedPath81_valid : ∀ i,(seamIntegratedPath81 i).Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

def seamIntegratedSpatialBox81 : Fin 3 → Fin 3 → RatInterval := ![![⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(-49/80:ℚ),(-21/40:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-7/10:ℚ),(-49/80:ℚ)⟩]]

theorem seamIntegratedPath81_geometry :
    ∀ (i : Fin 3) (k : Fin 7) (j : Fin 3),
      (seamIntegratedPath81 i).bounds k j = transverseCoupledPathBlocks seamIntegratedSpatialBox81 seamIntegratedMean (transverseMeshInterval i) k j := by
  decide +kernel

def seamIntegratedCell81KRange : TransverseTaylorCell 3 where
  path := seamIntegratedPath81
  rounded := ![![60221891449,30141965138,20157266496,10891930984,18521057487,1273957216,7314338446],![30141965138,56110686533,10721389703,-6063486224,11544841850,4531298162,-7043101890],![20157266496,10721389703,50949299785,-471189944,24138260005,26038004519,50651070700],![10891930984,-6063486224,-471189944,79451102672,38283625759,52613772113,63924435776],![18521057487,11544841850,24138260005,38283625759,78167551651,12965846539,75249823956],![1273957216,4531298162,26038004519,52613772113,12965846539,78109923123,65089416955],![7314338446,-7043101890,50651070700,63924435776,75249823956,65089416955,128596348978]]

theorem seamIntegratedCell81KRange_valid : seamIntegratedCell81KRange.Valid seamIntegratedP seamIntegratedKRange := by
  refine TransverseTaylorCell.valid_of_upper_rounding seamIntegratedPath81_valid ?_ ?_ ?_ <;> decide +kernel


theorem seamIntegratedCell81K0_growth {p : ℝ} (hp : seamIntegratedP.Contains p) {Y : Triple}
    (hY : ∀ i j,(seamIntegratedSpatialBox81 i j).Contains (Y i j))
    (hM : seamIntegratedMean.Contains (averageOffDiagonal Y))
    (hBox : ClosedCyclicBox ((((21/40:ℚ)):ℚ):ℝ) ((((7/10:ℚ)):ℚ):ℝ) ((((18/25:ℚ)):ℚ):ℝ) ((((91/100:ℚ)):ℚ):ℝ) Y) :
    tripleDeficit p ((((17111/12500:ℚ)):ℚ):ℝ) (orbitAverage Y)≤tripleDeficit p ((((17111/12500:ℚ)):ℚ):ℝ) Y := by
  have hp₂ : 2<p := (by norm_num [seamIntegratedP] : (2:ℝ)<seamIntegratedP.lo).trans_le hp.1
  apply TransverseTaylorCell.sound (c:=seamIntegratedCell81KRange) (P:=seamIntegratedP) (K:=seamIntegratedKRange)
    (by norm_num) seamIntegratedCell81KRange_valid hp (by norm_num [seamIntegratedKRange,RatInterval.Contains]) hp₂
    (by norm_num) (by norm_num) (by norm_num) hBox
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro i t ht r j
    change ((seamIntegratedPath81 i).bounds r j).Contains _
    rw [seamIntegratedPath81_geometry]
    have ht' : (transverseMeshInterval i).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(i.val:ℝ)/((3:ℕ):ℝ) := by positivity
    have right : ((i.val+1:ℕ):ℝ)/((3:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact transverseCoupledPathBlocks_contains hY hM ht' (left.trans ht.1) (ht.2.trans right) r j


theorem seamIntegratedCell81K1_growth {p : ℝ} (hp : seamIntegratedP.Contains p) {Y : Triple}
    (hY : ∀ i j,(seamIntegratedSpatialBox81 i j).Contains (Y i j))
    (hM : seamIntegratedMean.Contains (averageOffDiagonal Y))
    (hBox : ClosedCyclicBox ((((21/40:ℚ)):ℚ):ℝ) ((((7/10:ℚ)):ℚ):ℝ) ((((18/25:ℚ)):ℚ):ℝ) ((((91/100:ℚ)):ℚ):ℝ) Y) :
    tripleDeficit p ((((147/100:ℚ)):ℚ):ℝ) (orbitAverage Y)≤tripleDeficit p ((((147/100:ℚ)):ℚ):ℝ) Y := by
  have hp₂ : 2<p := (by norm_num [seamIntegratedP] : (2:ℝ)<seamIntegratedP.lo).trans_le hp.1
  apply TransverseTaylorCell.sound (c:=seamIntegratedCell81KRange) (P:=seamIntegratedP) (K:=seamIntegratedKRange)
    (by norm_num) seamIntegratedCell81KRange_valid hp (by norm_num [seamIntegratedKRange,RatInterval.Contains]) hp₂
    (by norm_num) (by norm_num) (by norm_num) hBox
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro i t ht r j
    change ((seamIntegratedPath81 i).bounds r j).Contains _
    rw [seamIntegratedPath81_geometry]
    have ht' : (transverseMeshInterval i).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(i.val:ℝ)/((3:ℕ):ℝ) := by positivity
    have right : ((i.val+1:ℕ):ℝ)/((3:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact transverseCoupledPathBlocks_contains hY hM ht' (left.trans ht.1) (ht.2.trans right) r j


private theorem seed81_matches :
    ∀ a b,seamIntegratedSpatialBox81 a b=(transverseMeanContractBox (seedBox 81) seamIntegratedMean) a b := by
  decide +kernel

theorem seed81_growth : SeedGrowth 81 := by
  intro p hp Y hY hM hBox j
  have hLeaf (a b : Fin 3) : (seamIntegratedSpatialBox81 a b).Contains (Y a b) := by
    rw [seed81_matches]
    exact transverseMeanContractBox_contains hY hM a b
  fin_cases j
  · exact seamIntegratedCell81K0_growth hp hLeaf hM hBox
  · exact seamIntegratedCell81K1_growth hp hLeaf hM hBox

private def seamIntegratedPath82Step0 : TransverseBlockModel where
  bounds := ![![⟨(-21/32:ℚ),(-133/240:ℚ)⟩,⟨(131/160:ℚ),(337/400:ℚ)⟩,⟨(131/160:ℚ),(337/400:ℚ)⟩],![⟨(159/200:ℚ),(41/50:ℚ)⟩,⟨(-77/120:ℚ),(-35/64:ℚ)⟩,⟨(131/160:ℚ),(337/400:ℚ)⟩],![⟨(111/800:ℚ),(319/1200:ℚ)⟩,⟨(107/600:ℚ),(473/1600:ℚ)⟩,⟨(131/80:ℚ),(267/160:ℚ)⟩],![⟨(131/160:ℚ),(337/400:ℚ)⟩,⟨(131/160:ℚ),(337/400:ℚ)⟩,⟨(-77/120:ℚ),(-35/64:ℚ)⟩],![⟨(13/80:ℚ),(219/800:ℚ)⟩,⟨(131/80:ℚ),(267/160:ℚ)⟩,⟨(107/600:ℚ),(473/1600:ℚ)⟩],![⟨(1291/800:ℚ),(329/200:ℚ)⟩,⟨(107/600:ℚ),(473/1600:ℚ)⟩,⟨(107/600:ℚ),(473/1600:ℚ)⟩],![⟨(383/400:ℚ),(1303/1200:ℚ)⟩,⟨(599/600:ℚ),(359/320:ℚ)⟩,⟨(599/600:ℚ),(359/320:ℚ)⟩]]
  powers := ![⟨![⟨(954308493282,1093078865091),(1870405967060,2060677060524)⟩,⟨(4511720898604,4724081959922),(5055548021194,5258806133450)⟩,⟨(4511720898604,4724081959922),(5055548021194,5258806133450)⟩],![⟨(3107477483922,3559350027088),(4343074172949,4784882789061)⟩,⟨(6730380222847,7047170804382),(7122433792595,7408790967182)⟩,⟨(6730380222847,7047170804382),(7122433792595,7408790967182)⟩],⟨(9961123376223,9961465306229),(14882551898096,14935253989086)⟩⟩,⟨![⟨(4012926192316,4230354208410),(4539198056317,4751185057787)⟩,⟨(905304168418,1040112375813),(1710376523911,1894133332349)⟩,⟨(4511720898604,4724081959922),(5055548021194,5258806133450)⟩],![⟨(6349315600358,6693333663082),(6750740714333,7066009901526)⟩,⟨(3027041529668,3477796156183),(4154060034464,4600357562120)⟩,⟨(6730380222847,7047170804382),(7122433792595,7408790967182)⟩],⟨(9024508478834,9032674836688),(13527231819878,13563615181724)⟩⟩,⟨![⟨(3855558590,6072586634),(51279709860,69548119040)⟩,⟨(10469006238,15564027068),(78261795824,103580819527)⟩,⟨(63559417367394,71193707260021),(68228731209499,76756875751728)⟩],![⟨(200272502122,315433442477),(725649140639,984161824421)⟩,⟨(329185277872,489392064272),(895503923549,1185214692707)⟩,⟨(23703762668336,26550884357797),(24501052321720,27563523394133)⟩],⟨(246801697641656,253937571920626),(343478308466379,354449519930434)⟩⟩,⟨![⟨(4511720898604,4724081959922),(5055548021194,5258806133450)⟩,⟨(4511720898604,4724081959922),(5055548021194,5258806133450)⟩,⟨(905304168418,1040112375813),(1710376523911,1894133332349)⟩],![⟨(6730380222847,7047170804382),(7122433792595,7408790967182)⟩,⟨(6730380222847,7047170804382),(7122433792595,7408790967182)⟩,⟨(3027041529668,3477796156183),(4154060034464,4600357562120)⟩],⟨(9875727544020,9876815892214),(14542652721857,14591153755881)⟩⟩,⟨![⟨(7230967238,10982472387),(57632761411,77638650765)⟩,⟨(63559417367394,71193707260021),(68228731209499,76756875751728)⟩,⟨(10469006238,15564027068),(78261795824,103580819527)⟩],![⟨(273835445769,415904279678),(769061681443,1036023779496)⟩,⟨(23703762668336,26550884357797),(24501052321720,27563523394133)⟩,⟨(329185277872,489392064272),(895503923549,1185214692707)⟩],⟨(246824411309494,253961150104308),(343540923620974,354514709627776)⟩⟩,⟨![⟨(60170823773971,67172002580251),(64657980150898,72500381374089)⟩,⟨(10469006238,15564027068),(78261795824,103580819527)⟩,⟨(10469006238,15564027068),(78261795824,103580819527)⟩],![⟨(23105397622785,25793827163904),(23894080856938,26792206788220)⟩,⟨(329185277872,489392064272),(895503923549,1185214692707)⟩,⟨(329185277872,489392064272),(895503923549,1185214692707)⟩],⟨(224490290638957,230786567834152),(311461530060549,321130595237145)⟩⟩,⟨![⟨(8412640973416,8497094238585),(13617954733720,13878336560636)⟩,⟨(9933831213316,9937643089961),(15391883354864,15804435617489)⟩,⟨(9933831213316,9937643089961),(15391883354864,15804435617489)⟩],![⟨(9176029257454,9268146065306),(11550094749502,11770938101587)⟩,⟨(9967026950298,9970851565035),(12229334467749,12557120190183)⟩,⟨(9967026950298,9970851565035),(12229334467749,12557120190183)⟩],⟨(60613920955728,61592796334860),(138146986728671,141409876747075)⟩⟩]
  eps := ![![(1287/20000:ℚ),(1287/20000:ℚ),(923/50000:ℚ)],![(6263/100000:ℚ),(1921/100000:ℚ),(3049/50000:ℚ)],![(17007/50000:ℚ),(2211/50000:ℚ),(1031/25000:ℚ)],![(923/50000:ℚ),(3049/50000:ℚ),(3049/50000:ℚ)],![(3973/100000:ℚ),(30739/100000:ℚ),(1031/25000:ℚ)],![(4181/100000:ℚ),(4181/100000:ℚ),(30309/100000:ℚ)],![(1397/20000:ℚ),(1397/20000:ℚ),(841/12500:ℚ)]]

private def seamIntegratedPath82Step1 : TransverseBlockModel where
  bounds := ![![⟨(-161/240:ℚ),(-91/160:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩],![⟨(77/100:ℚ),(131/160:ℚ)⟩,⟨(-203/320:ℚ),(-259/480:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩],![⟨(119/1200:ℚ),(1/4:ℚ)⟩,⟨(59/320:ℚ),(781/2400:ℚ)⟩,⟨(327/200:ℚ),(679/400:ℚ)⟩],![⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(-203/320:ℚ),(-259/480:ℚ)⟩],![⟨(11/75:ℚ),(169/600:ℚ)⟩,⟨(327/200:ℚ),(679/400:ℚ)⟩,⟨(59/320:ℚ),(781/2400:ℚ)⟩],![⟨(127/80:ℚ),(33/20:ℚ)⟩,⟨(59/320:ℚ),(781/2400:ℚ)⟩,⟨(59/320:ℚ),(781/2400:ℚ)⟩],![⟨(11/12:ℚ),(861/800:ℚ)⟩,⟨(321/320:ℚ),(2779/2400:ℚ)⟩,⟨(321/320:ℚ),(2779/2400:ℚ)⟩]]
  powers := ![⟨![⟨(1058247400814,1204911879601),(2041391229640,2237715544252)⟩,⟨(4484368467504,4697092415132),(5614668343219,5805109324597)⟩,⟨(4484368467504,4697092415132),(5614668343219,5805109324597)⟩],![⟨(3271480915454,3724881550266),(4536249945114,4972509368809)⟩,⟨(6710050171616,7028353266383),(7503983886156,7758507567372)⟩,⟨(6710050171616,7028353266383),(7503983886156,7758507567372)⟩],⟨(10046819115922,10047236347849),(17581961221707,17670389193809)⟩⟩,⟨![⟨(3533727743498,3752668652266),(4511720898604,4724081959922)⟩,⟨(858208746348,989052796302),(1634320834522,1814670267067)⟩,⟨(4484368467504,4697092415132),(5614668343219,5805109324597)⟩],![⟨(5960073778882,6329345002977),(6730380222847,7047170804382)⟩,⟨(2947649783976,3397053774806),(4061114160865,4509263397499)⟩,⟨(6710050171616,7028353266383),(7503983886156,7758507567372)⟩],⟨(8118418036978,8133344576109),(14405062255610,14451882946877)⟩⟩,⟨![⟨(1012827644,1723341843),(40160696352,55242717282)⟩,⟨(11953472660,17635290782),(114685991303,148473593759)⟩,⟨(63196290783980,70762093466442),(72742242617889,82156690462013)⟩],![⟨(102992148121,175242726646),(642571141659,883883476485)⟩,⟨(351633323914,518774425727),(1083005814979,1402069804533)⟩,⟨(23640468267347,26470683712162),(25244520159512,28511716905704)⟩],⟨(244354226747225,251397060064755),(386585330724344,399352994219621)⟩⟩,⟨![⟨(4484368467504,4697092415132),(5614668343219,5805109324597)⟩,⟨(4484368467504,4697092415132),(5614668343219,5805109324597)⟩,⟨(858208746348,989052796302),(1634320834522,1814670267067)⟩],![⟨(6710050171616,7028353266383),(7503983886156,7758507567372)⟩,⟨(6710050171616,7028353266383),(7503983886156,7758507567372)⟩,⟨(2947649783976,3397053774806),(4061114160865,4509263397499)⟩],⟨(9699335828157,9701945473926),(16661414984022,16737208821161)⟩⟩,⟨![⟨(4808383060,7477266017),(64557560041,86398848303)⟩,⟨(63196290783980,70762093466442),(72742242617889,82156690462013)⟩,⟨(11953472660,17635290782),(114685991303,148473593759)⟩],![⟨(223530204323,347600176337),(813722265164,1089022981989)⟩,⟨(23640468267347,26470683712162),(25244520159512,28511716905704)⟩,⟨(351633323914,518774425727),(1083005814979,1402069804533)⟩],⟨(244379660248860,251423459265322),(386838851019095,399617216630006)⟩⟩,⟨![⟨(56581766529481,62927526494241),(65398048767965,73381417712260)⟩,⟨(11953472660,17635290782),(114685991303,148473593759)⟩,⟨(11953472660,17635290782),(114685991303,148473593759)⟩],![⟨(22451689862277,24969692452301),(24021321861511,26953688783200)⟩,⟨(351633323914,518774425727),(1083005814979,1402069804533)⟩,⟨(351633323914,518774425727),(1083005814979,1402069804533)⟩],⟨(201816777447174,207280825353702),(318705308527566,328666424789120)⟩⟩,⟨![⟨(7072965303634,7215939721560),(13172686823492,13397210913355)⟩,⟨(10117691958487,10124955316447),(17329654088693,17924030496421)⟩,⟨(10117691958487,10124955316447),(17329654088693,17924030496421)⟩],![⟨(8417413253912,8587564627311),(11372292929831,11566129901281)⟩,⟨(10054751570240,10061969744123),(12925140832352,13368450245109)⟩,⟨(10054751570240,10061969744123),(12925140832352,13368450245109)⟩],⟨(57048659387898,57938723699007),(158525282407294,162468114305285)⟩⟩]
  eps := ![![(1483/20000:ℚ),(1483/20000:ℚ),(729/20000:ℚ)],![(1877/25000:ℚ),(3797/100000:ℚ),(899/12500:ℚ)],![(20629/50000:ℚ),(5977/100000:ℚ),(5621/100000:ℚ)],![(729/20000:ℚ),(899/12500:ℚ),(899/12500:ℚ)],![(5501/100000:ℚ),(3597/10000:ℚ),(5621/100000:ℚ)],![(2889/50000:ℚ),(2889/50000:ℚ),(8471/25000:ℚ)],![(273/3125:ℚ),(273/3125:ℚ),(8271/100000:ℚ)]]

private def seamIntegratedPath82Step2 : TransverseBlockModel where
  bounds := ![![⟨(-329/480:ℚ),(-7/12:ℚ)⟩,⟨(653/800:ℚ),(71/80:ℚ)⟩,⟨(653/800:ℚ),(71/80:ℚ)⟩],![⟨(149/200:ℚ),(327/400:ℚ)⟩,⟨(-301/480:ℚ),(-511/960:ℚ)⟩,⟨(653/800:ℚ),(71/80:ℚ)⟩],![⟨(143/2400:ℚ),(281/1200:ℚ)⟩,⟨(457/2400:ℚ),(341/960:ℚ)⟩,⟨(653/400:ℚ),(1381/800:ℚ)⟩],![⟨(653/800:ℚ),(71/80:ℚ)⟩,⟨(653/800:ℚ),(71/80:ℚ)⟩,⟨(-301/480:ℚ),(-511/960:ℚ)⟩],![⟨(157/1200:ℚ),(139/480:ℚ)⟩,⟨(653/400:ℚ),(1381/800:ℚ)⟩,⟨(457/2400:ℚ),(341/960:ℚ)⟩],![⟨(1249/800:ℚ),(331/200:ℚ)⟩,⟨(457/2400:ℚ),(341/960:ℚ)⟩,⟨(457/2400:ℚ),(341/960:ℚ)⟩],![⟨(1051/1200:ℚ),(16/15:ℚ)⟩,⟨(2419/2400:ℚ),(5731/4800:ℚ)⟩,⟨(2419/2400:ℚ),(5731/4800:ℚ)⟩]]
  powers := ![⟨![⟨(1170439149777,1324914879182),(2223819576693,2425660282407)⟩,⟨(4457140386261,4670216120204),(6218849971510,6391920377961)⟩,⟨(4457140386261,4670216120204),(6218849971510,6391920377961)⟩],![⟨(3439657909553,3893627400041),(4733585521847,5163220305304)⟩,⟨(6689750561568,7009557295766),(7895385799973,8115114147778)⟩,⟨(6689750561568,7009557295766),(7895385799973,8115114147778)⟩],⟨(10147303690501,10148622994037),(20685496172207,20819601105100)⟩⟩,⟨![⟨(3098717362365,3315782406119),(4484368467504,4697092415132)⟩,⟨(812972162770,939855855704),(1560826132439,1737679662816)⟩,⟨(4457140386261,4670216120204),(6218849971510,6391920377961)⟩],![⟨(5583023039260,5974113609510),(6710050171616,7028353266383)⟩,⟨(2869302527220,3317125610792),(3969209400715,4418951162931)⟩,⟨(6689750561568,7009557295766),(7895385799973,8115114147778)⟩],⟨(7324204337620,7344330603190),(15395676673584,15454852720792)⟩⟩,⟨![⟨(133351124,255104422),(30953502202,43223410053)⟩,⟨(13590196437,19901856655),(162526027699,206210985285)⟩,⟨(62834687903012,70332441879213),(77470943193721,87836028815566)⟩],![⟨(37561860512,71856885991),(564494410816,788258893306)⟩,⟨(374814011498,548887925376),(1288120906496,1634351648481)⟩,⟨(23577246410093,26390603154892),(25997492421447,29475780199975)⟩],⟨(241941366162297,248892695671658),(434344193754459,449154089993367)⟩⟩,⟨![⟨(4457140386261,4670216120204),(6218849971510,6391920377961)⟩,⟨(4457140386261,4670216120204),(6218849971510,6391920377961)⟩,⟨(812972162770,939855855704),(1560826132439,1737679662816)⟩],![⟨(6689750561568,7009557295766),(7895385799973,8115114147778)⟩,⟨(6689750561568,7009557295766),(7895385799973,8115114147778)⟩,⟨(2869302527220,3317125610792),(3969209400715,4418951162931)⟩],⟨(9527916735771,9531977942843),(19090660558103,19200724863511)⟩⟩,⟨![⟨(3051681867,4871851298),(72087303442,95862965750)⟩,⟨(62834687903012,70332441879213),(77470943193721,87836028815566)⟩,⟨(13590196437,19901856655),(162526027699,206210985285)⟩],![⟨(178279925772,284614623999),(859630180294,1143151353888)⟩,⟨(23577246410093,26390603154892),(25997492421447,29475780199975)⟩,⟨(374814011498,548887925376),(1288120906496,1634351648481)⟩],⟨(241960839474065,248912906591227),(434794200711817,449623580315991)⟩⟩,⟨![⟨(53152254799569,58887125662148),(66144310388295,74270446100558)⟩,⟨(13590196437,19901856655),(162526027699,206210985285)⟩,⟨(13590196437,19901856655),(162526027699,206210985285)⟩],![⟨(21806039272874,24158805298058),(24148852379329,27115651043916)⟩,⟨(374814011498,548887925376),(1288120906496,1634351648481)⟩,⟨(374814011498,548887925376),(1288120906496,1634351648481)⟩],⟨(181115567975184,185840246344226),(326274434623137,336542345847942)⟩⟩,⟨![⟨(5899802186839,6082477518799),(12738189737880,12928683978367)⟩,⟨(10300121553961,10318819461089),(19440587780605,20249621079703)⟩,⟨(10300121553961,10318819461089),(19440587780605,20249621079703)⟩],![⟨(7691207186168,7929349717292),(11195674574309,11363101152861)⟩,⟨(10138952691566,10157358027349),(13637383368948,14204912364602)⟩,⟨(10138952691566,10157358027349),(13637383368948,14204912364602)⟩],⟨(54153616883262,54973053612027),(182584994446077,187361464671728)⟩⟩]
  eps := ![![(4181/50000:ℚ),(4181/50000:ℚ),(5399/100000:ℚ)],![(8791/100000:ℚ),(2839/50000:ℚ),(8279/100000:ℚ)],![(1211/2500:ℚ),(3761/50000:ℚ),(3543/50000:ℚ)],![(5399/100000:ℚ),(8279/100000:ℚ),(8279/100000:ℚ)],![(219/3125:ℚ),(40847/100000:ℚ),(3543/50000:ℚ)],![(3691/50000:ℚ),(3691/50000:ℚ),(3699/10000:ℚ)],![(5247/50000:ℚ),(5247/50000:ℚ),(2439/25000:ℚ)]]

private def seamIntegratedPath82Step3 : TransverseBlockModel where
  bounds := ![![⟨(-7/10:ℚ),(-287/480:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(18/25:ℚ),(653/800:ℚ)⟩,⟨(-119/192:ℚ),(-21/40:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(1/50:ℚ),(131/600:ℚ)⟩,⟨(943/4800:ℚ),(77/200:ℚ)⟩,⟨(163/100:ℚ),(351/200:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-119/192:ℚ),(-21/40:ℚ)⟩],![⟨(23/200:ℚ),(119/400:ℚ)⟩,⟨(163/100:ℚ),(351/200:ℚ)⟩,⟨(943/4800:ℚ),(77/200:ℚ)⟩],![⟨(307/200:ℚ),(83/50:ℚ)⟩,⟨(943/4800:ℚ),(77/200:ℚ)⟩,⟨(943/4800:ℚ),(77/200:ℚ)⟩],![⟨(167/200:ℚ),(2537/2400:ℚ)⟩,⟨(4861/4800:ℚ),(123/100:ℚ)⟩,⟨(4861/4800:ℚ),(123/100:ℚ)⟩]]
  powers := ![⟨![⟨(1291307948384,1453457952953),(2418188765938,2624929538545)⟩,⟨(4430036278687,4643452772273),(6870443008811,7021101011446)⟩,⟨(4430036278687,4643452772273),(6870443008811,7021101011446)⟩],![⟨(3612006353214,4065567293037),(4935079114160,5356999058254)⟩,⟨(6669481393636,6990782900782),(8296634475077,8478566612059)⟩,⟨(6669481393636,6990782900782),(8296634475077,8478566612059)⟩],⟨(10263847368948,10266224084859),(24241463203746,24433056061897)⟩⟩,⟨![⟨(2705100071017,2917405931604),(4457140386261,4670216120204)⟩,⟨(769545012035,892477729600),(1489834462670,1663112001580)⟩,⟨(4430036278687,4643452772273),(6870443008811,7021101011446)⟩],![⟨(5218171433290,5627712059419),(6689750561568,7009557295766)⟩,⟨(2792000043667,3238014438454),(3878345994768,4329423121687)⟩,⟨(6669481393636,6990782900782),(8296634475077,8478566612059)⟩],⟨(6628662849763,6652724998237),(16510132862820,16583893606720)⟩⟩,⟨![⟨(1730211,4254638),(23425980646,33242996953)⟩,⟨(15389213057,22375059952),(223941046531,278918766347)⟩,⟨(62474604649644,69904746562160),(82421251188385,93804341869379)⟩],![⟨(4325530626,10636591795),(491425501617,697364891474)⟩,⟨(398726868240,579726692132),(1510818327085,1881725527713)⟩,⟨(23514097124333,26310642689662),(26759929282516,30455707946975)⟩],⟨(239554788428013,246415829284730),(487177655123469,504303434178931)⟩⟩,⟨![⟨(4430036278687,4643452772273),(6870443008811,7021101011446)⟩,⟨(4430036278687,4643452772273),(6870443008811,7021101011446)⟩,⟨(769545012035,892477729600),(1489834462670,1663112001580)⟩],![⟨(6669481393636,6990782900782),(8296634475077,8478566612059)⟩,⟨(6669481393636,6990782900782),(8296634475077,8478566612059)⟩,⟨(2792000043667,3238014438454),(3878345994768,4329423121687)⟩],⟨(9361305351116,9366751585045),(21868255986984,22020912084397)⟩⟩,⟨![⟨(1826322225,3003425761),(80256116490,106065987022)⟩,⟨(62474604649644,69904746562160),(82421251188385,93804341869379)⟩,⟨(15389213057,22375059952),(223941046531,278918766347)⟩],![⟨(138096198618,227102136859),(906784735446,1198401096202)⟩,⟨(23514097124333,26310642689662),(26759929282516,30455707946975)⟩,⟨(398726868240,579726692132),(1510818327085,1881725527713)⟩],⟨(239566912454331,246428411432837),(487831230014333,504986003227905)⟩⟩,⟨![⟨(49877700638822,55044173065593),(66896797890844,75167514562414)⟩,⟨(15389213057,22375059952),(223941046531,278918766347)⟩,⟨(15389213057,22375059952),(223941046531,278918766347)⟩],![⟨(21168479512279,23361170119829),(24276672191480,27278093541304)⟩,⟨(398726868240,579726692132),(1510818327085,1881725527713)⟩,⟨(398726868240,579726692132),(1510818327085,1881725527713)⟩],⟨(162244075704670,166313683780106),(334209088249979,344800353821639)⟩⟩,⟨![⟨(4878790533011,5085390214997),(12314296201342,12472534604112)⟩,⟨(10484951813153,10515449622963),(21734225459786,22794094451926)⟩,⟨(10484951813153,10515449622963),(21734225459786,22794094451926)⟩],![⟨(6997440615313,7293757703749),(11020242332242,11161852174679)⟩,⟨(10223454570491,10253191757523),(14365936585224,15066491144112)⟩,⟨(10223454570491,10253191757523),(14365936585224,15066491144112)⟩],⟨(51867293581013,52631945669786),(210893357911344,216687881985041)⟩⟩]
  eps := ![![(4639/50000:ℚ),(4639/50000:ℚ),(711/10000:ℚ)],![(5057/50000:ℚ),(3781/50000:ℚ),(9357/100000:ℚ)],![(27711/50000:ℚ),(9057/100000:ℚ),(4259/50000:ℚ)],![(711/10000:ℚ),(9357/100000:ℚ),(9357/100000:ℚ)],![(4247/50000:ℚ),(45393/100000:ℚ),(4259/50000:ℚ)],![(8993/100000:ℚ),(8993/100000:ℚ),(39713/100000:ℚ)],![(383/3125:ℚ),(383/3125:ℚ),(2797/25000:ℚ)]]

private def seamIntegratedPath82 : Fin 4 → TransverseBlockModel := ![seamIntegratedPath82Step0,seamIntegratedPath82Step1,seamIntegratedPath82Step2,seamIntegratedPath82Step3]

private theorem seamIntegratedPath82Step0_valid :
    seamIntegratedPath82Step0.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath82Step1_valid :
    seamIntegratedPath82Step1.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath82Step2_valid :
    seamIntegratedPath82Step2.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath82Step3_valid :
    seamIntegratedPath82Step3.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath82_valid : ∀ i,(seamIntegratedPath82 i).Valid seamIntegratedP seamIntegratedKRange := by
  intro i
  fin_cases i
  · exact seamIntegratedPath82Step0_valid
  · exact seamIntegratedPath82Step1_valid
  · exact seamIntegratedPath82Step2_valid
  · exact seamIntegratedPath82Step3_valid

def seamIntegratedSpatialBox82 : Fin 3 → Fin 3 → RatInterval := ![![⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(-49/80:ℚ),(-21/40:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-49/80:ℚ),(-21/40:ℚ)⟩]]

theorem seamIntegratedPath82_geometry :
    ∀ (i : Fin 4) (k : Fin 7) (j : Fin 3),
      (seamIntegratedPath82 i).bounds k j = transverseCoupledPathBlocks seamIntegratedSpatialBox82 seamIntegratedMean (transverseMeshInterval i) k j := by
  decide +kernel

def seamIntegratedCell82KRange : TransverseTaylorCell 4 where
  path := seamIntegratedPath82
  rounded := ![![97982032078,46629144848,32571245304,17983660398,29777104126,2064920521,12606798059],![46629144848,94523284942,16659709763,-11835825753,17561503422,6948455211,-13197163679],![32571245304,16659709763,94772900246,-926979482,45397640819,49012574952,97670299826],![17983660398,-11835825753,-926979482,143542610739,70498082085,97785811264,120904500153],![29777104126,17561503422,45397640819,70498082085,144359666949,23308459713,141667462643],![2064920521,6948455211,49012574952,97785811264,23308459713,144092114278,124515755769],![12606798059,-13197163679,97670299826,120904500153,141667462643,124515755769,243728643978]]

private theorem seamIntegratedCell82KRange_round0 : ∀ (b : Fin 7), 0≤b →
    |transverseScale*seamIntegratedCell82KRange.matrix seamIntegratedKRange 0 b-(seamIntegratedCell82KRange.rounded 0 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell82KRange_round1 : ∀ (b : Fin 7), 1≤b →
    |transverseScale*seamIntegratedCell82KRange.matrix seamIntegratedKRange 1 b-(seamIntegratedCell82KRange.rounded 1 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell82KRange_round2 : ∀ (b : Fin 7), 2≤b →
    |transverseScale*seamIntegratedCell82KRange.matrix seamIntegratedKRange 2 b-(seamIntegratedCell82KRange.rounded 2 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell82KRange_round3 : ∀ (b : Fin 7), 3≤b →
    |transverseScale*seamIntegratedCell82KRange.matrix seamIntegratedKRange 3 b-(seamIntegratedCell82KRange.rounded 3 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell82KRange_round4 : ∀ (b : Fin 7), 4≤b →
    |transverseScale*seamIntegratedCell82KRange.matrix seamIntegratedKRange 4 b-(seamIntegratedCell82KRange.rounded 4 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell82KRange_round5 : ∀ (b : Fin 7), 5≤b →
    |transverseScale*seamIntegratedCell82KRange.matrix seamIntegratedKRange 5 b-(seamIntegratedCell82KRange.rounded 5 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell82KRange_round6 : ∀ (b : Fin 7), 6≤b →
    |transverseScale*seamIntegratedCell82KRange.matrix seamIntegratedKRange 6 b-(seamIntegratedCell82KRange.rounded 6 b:ℚ)|≤1 := by
  decide +kernel

theorem seamIntegratedCell82KRange_valid : seamIntegratedCell82KRange.Valid seamIntegratedP seamIntegratedKRange := by
  refine TransverseTaylorCell.valid_of_upper_rounding seamIntegratedPath82_valid ?_ ?_ ?_
  · decide +kernel
  · intro a
    fin_cases a
    · exact seamIntegratedCell82KRange_round0
    · exact seamIntegratedCell82KRange_round1
    · exact seamIntegratedCell82KRange_round2
    · exact seamIntegratedCell82KRange_round3
    · exact seamIntegratedCell82KRange_round4
    · exact seamIntegratedCell82KRange_round5
    · exact seamIntegratedCell82KRange_round6
  · decide +kernel


theorem seamIntegratedCell82K0_growth {p : ℝ} (hp : seamIntegratedP.Contains p) {Y : Triple}
    (hY : ∀ i j,(seamIntegratedSpatialBox82 i j).Contains (Y i j))
    (hM : seamIntegratedMean.Contains (averageOffDiagonal Y))
    (hBox : ClosedCyclicBox ((((21/40:ℚ)):ℚ):ℝ) ((((7/10:ℚ)):ℚ):ℝ) ((((18/25:ℚ)):ℚ):ℝ) ((((91/100:ℚ)):ℚ):ℝ) Y) :
    tripleDeficit p ((((17111/12500:ℚ)):ℚ):ℝ) (orbitAverage Y)≤tripleDeficit p ((((17111/12500:ℚ)):ℚ):ℝ) Y := by
  have hp₂ : 2<p := (by norm_num [seamIntegratedP] : (2:ℝ)<seamIntegratedP.lo).trans_le hp.1
  apply TransverseTaylorCell.sound (c:=seamIntegratedCell82KRange) (P:=seamIntegratedP) (K:=seamIntegratedKRange)
    (by norm_num) seamIntegratedCell82KRange_valid hp (by norm_num [seamIntegratedKRange,RatInterval.Contains]) hp₂
    (by norm_num) (by norm_num) (by norm_num) hBox
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro i t ht r j
    change ((seamIntegratedPath82 i).bounds r j).Contains _
    rw [seamIntegratedPath82_geometry]
    have ht' : (transverseMeshInterval i).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(i.val:ℝ)/((4:ℕ):ℝ) := by positivity
    have right : ((i.val+1:ℕ):ℝ)/((4:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact transverseCoupledPathBlocks_contains hY hM ht' (left.trans ht.1) (ht.2.trans right) r j


theorem seamIntegratedCell82K1_growth {p : ℝ} (hp : seamIntegratedP.Contains p) {Y : Triple}
    (hY : ∀ i j,(seamIntegratedSpatialBox82 i j).Contains (Y i j))
    (hM : seamIntegratedMean.Contains (averageOffDiagonal Y))
    (hBox : ClosedCyclicBox ((((21/40:ℚ)):ℚ):ℝ) ((((7/10:ℚ)):ℚ):ℝ) ((((18/25:ℚ)):ℚ):ℝ) ((((91/100:ℚ)):ℚ):ℝ) Y) :
    tripleDeficit p ((((147/100:ℚ)):ℚ):ℝ) (orbitAverage Y)≤tripleDeficit p ((((147/100:ℚ)):ℚ):ℝ) Y := by
  have hp₂ : 2<p := (by norm_num [seamIntegratedP] : (2:ℝ)<seamIntegratedP.lo).trans_le hp.1
  apply TransverseTaylorCell.sound (c:=seamIntegratedCell82KRange) (P:=seamIntegratedP) (K:=seamIntegratedKRange)
    (by norm_num) seamIntegratedCell82KRange_valid hp (by norm_num [seamIntegratedKRange,RatInterval.Contains]) hp₂
    (by norm_num) (by norm_num) (by norm_num) hBox
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro i t ht r j
    change ((seamIntegratedPath82 i).bounds r j).Contains _
    rw [seamIntegratedPath82_geometry]
    have ht' : (transverseMeshInterval i).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(i.val:ℝ)/((4:ℕ):ℝ) := by positivity
    have right : ((i.val+1:ℕ):ℝ)/((4:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact transverseCoupledPathBlocks_contains hY hM ht' (left.trans ht.1) (ht.2.trans right) r j


private theorem seed82_matches :
    ∀ a b,seamIntegratedSpatialBox82 a b=(transverseMeanContractBox (seedBox 82) seamIntegratedMean) a b := by
  decide +kernel

theorem seed82_growth : SeedGrowth 82 := by
  intro p hp Y hY hM hBox j
  have hLeaf (a b : Fin 3) : (seamIntegratedSpatialBox82 a b).Contains (Y a b) := by
    rw [seed82_matches]
    exact transverseMeanContractBox_contains hY hM a b
  fin_cases j
  · exact seamIntegratedCell82K0_growth hp hLeaf hM hBox
  · exact seamIntegratedCell82K1_growth hp hLeaf hM hBox

private def seamIntegratedPath83Step0 : TransverseBlockModel where
  bounds := ![![⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(163/200:ℚ),(169/200:ℚ)⟩,⟨(163/200:ℚ),(169/200:ℚ)⟩],![⟨(163/200:ℚ),(169/200:ℚ)⟩,⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(163/200:ℚ),(169/200:ℚ)⟩],![⟨(23/200:ℚ),(93/400:ℚ)⟩,⟨(23/200:ℚ),(93/400:ℚ)⟩,⟨(163/100:ℚ),(83/50:ℚ)⟩],![⟨(163/200:ℚ),(169/200:ℚ)⟩,⟨(163/200:ℚ),(169/200:ℚ)⟩,⟨(-7/10:ℚ),(-49/80:ℚ)⟩],![⟨(23/200:ℚ),(93/400:ℚ)⟩,⟨(163/100:ℚ),(83/50:ℚ)⟩,⟨(23/200:ℚ),(93/400:ℚ)⟩],![⟨(163/100:ℚ),(83/50:ℚ)⟩,⟨(23/200:ℚ),(93/400:ℚ)⟩,⟨(23/200:ℚ),(93/400:ℚ)⟩],![⟨(93/100:ℚ),(419/400:ℚ)⟩,⟨(93/100:ℚ),(419/400:ℚ)⟩,⟨(93/100:ℚ),(419/400:ℚ)⟩]]
  powers := ![⟨![⟨(1421288526898,1590918195313),(2418188765938,2624929538545)⟩,⟨(4430036278687,4643452772273),(5115518994856,5317563179233)⟩,⟨(4430036278687,4643452772273),(5115518994856,5317563179233)⟩],![⟨(3788524186653,4240681570177),(4935079114160,5356999058254)⟩,⟨(6669481393636,6990782900782),(7164341577475,7447306717878)⟩,⟨(6669481393636,6990782900782),(7164341577475,7447306717878)⟩],⟨(10492711389315,10497199038200),(16308422282820,16379491669019)⟩⟩,⟨![⟨(4430036278687,4643452772273),(5115518994856,5317563179233)⟩,⟨(1421288526898,1590918195313),(2418188765938,2624929538545)⟩,⟨(4430036278687,4643452772273),(5115518994856,5317563179233)⟩],![⟨(6669481393636,6990782900782),(7164341577475,7447306717878)⟩,⟨(3788524186653,4240681570177),(4935079114160,5356999058254)⟩,⟨(6669481393636,6990782900782),(7164341577475,7447306717878)⟩],⟨(10492711389315,10497199038200),(16308422282820,16379491669019)⟩⟩,⟨![⟨(1826322225,3003425761),(30085925083,42081003673)⟩,⟨(1826322225,3003425761),(30085925083,42081003673)⟩,⟨(62474604649644,69904746562160),(66896797890844,75167514562414)⟩],![⟨(138096198618,227102136859),(556567003532,778466942698)⟩,⟨(138096198618,227102136859),(556567003532,778466942698)⟩,⟨(23514097124333,26310642689662),(24276672191480,27278093541304)⟩],⟨(239476796133323,246334890087126),(330593806026330,341037522311171)⟩⟩,⟨![⟨(4430036278687,4643452772273),(5115518994856,5317563179233)⟩,⟨(4430036278687,4643452772273),(5115518994856,5317563179233)⟩,⟨(1421288526898,1590918195313),(2418188765938,2624929538545)⟩],![⟨(6669481393636,6990782900782),(7164341577475,7447306717878)⟩,⟨(6669481393636,6990782900782),(7164341577475,7447306717878)⟩,⟨(3788524186653,4240681570177),(4935079114160,5356999058254)⟩],⟨(10492711389315,10497199038200),(16308422282820,16379491669019)⟩⟩,⟨![⟨(1826322225,3003425761),(30085925083,42081003673)⟩,⟨(62474604649644,69904746562160),(66896797890844,75167514562414)⟩,⟨(1826322225,3003425761),(30085925083,42081003673)⟩],![⟨(138096198618,227102136859),(556567003532,778466942698)⟩,⟨(23514097124333,26310642689662),(24276672191480,27278093541304)⟩,⟨(138096198618,227102136859),(556567003532,778466942698)⟩],⟨(239476796133323,246334890087126),(330593806026330,341037522311171)⟩⟩,⟨![⟨(62474604649644,69904746562160),(66896797890844,75167514562414)⟩,⟨(1826322225,3003425761),(30085925083,42081003673)⟩,⟨(1826322225,3003425761),(30085925083,42081003673)⟩],![⟨(23514097124333,26310642689662),(24276672191480,27278093541304)⟩,⟨(138096198618,227102136859),(556567003532,778466942698)⟩,⟨(138096198618,227102136859),(556567003532,778466942698)⟩],⟨(239476796133323,246334890087126),(330593806026330,341037522311171)⟩⟩,⟨![⟨(7491385313580,7617475342085),(11900840061711,12028543577668)⟩,⟨(7491385313580,7617475342085),(11900840061711,12028543577668)⟩,⟨(7491385313580,7617475342085),(11900840061711,12028543577668)⟩],![⟨(8661562392855,8807348065770),(10845998882860,10962383288013)⟩,⟨(8661562392855,8807348065770),(10845998882860,10962383288013)⟩,⟨(8661562392855,8807348065770),(10845998882860,10962383288013)⟩],⟨(40699075358050,41210142771875),(92479638004595,94326747000810)⟩⟩]
  eps := ![![(5769/100000:ℚ),(5769/100000:ℚ),(2333/100000:ℚ)],![(5769/100000:ℚ),(2333/100000:ℚ),(5769/100000:ℚ)],![(10353/25000:ℚ),(2081/50000:ℚ),(2081/50000:ℚ)],![(2333/100000:ℚ),(5769/100000:ℚ),(5769/100000:ℚ)],![(2081/50000:ℚ),(10353/25000:ℚ),(2081/50000:ℚ)],![(2081/50000:ℚ),(2081/50000:ℚ),(10353/25000:ℚ)],![(6861/100000:ℚ),(6861/100000:ℚ),(6861/100000:ℚ)]]

private def seamIntegratedPath83 : Fin 1 → TransverseBlockModel := ![seamIntegratedPath83Step0]

private theorem seamIntegratedPath83_valid : ∀ i,(seamIntegratedPath83 i).Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

def seamIntegratedSpatialBox83 : Fin 3 → Fin 3 → RatInterval := ![![⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(163/200:ℚ),(169/200:ℚ)⟩,⟨(163/200:ℚ),(169/200:ℚ)⟩],![⟨(163/200:ℚ),(169/200:ℚ)⟩,⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(163/200:ℚ),(169/200:ℚ)⟩],![⟨(163/200:ℚ),(169/200:ℚ)⟩,⟨(163/200:ℚ),(169/200:ℚ)⟩,⟨(-7/10:ℚ),(-49/80:ℚ)⟩]]

theorem seamIntegratedPath83_geometry :
    ∀ (i : Fin 1) (k : Fin 7) (j : Fin 3),
      (seamIntegratedPath83 i).bounds k j = transverseCoupledPathBlocks seamIntegratedSpatialBox83 seamIntegratedMean (transverseMeshInterval i) k j := by
  decide +kernel

def seamIntegratedCell83KRange : TransverseTaylorCell 1 where
  path := seamIntegratedPath83
  rounded := ![![9368220673,4684110336,2752154646,1138672619,2989559351,-237404705,1613482027],![4684110336,9368220673,1376077323,-1850886733,1138672619,-474809409,-1613482028],![2752154646,1376077323,7380842013,553980643,3651772988,3729069024,6826861369],![1138672619,-1850886733,553980643,11277399546,5638699773,7625626557,8736492118],![2989559351,1138672619,3651772988,5638699773,11277399546,2540907427,10723418903],![-237404705,-474809409,3729069024,7625626557,2540907427,11354695581,8813788154],![1613482027,-1613482028,6826861369,8736492118,10723418903,8813788154,17550280273]]

theorem seamIntegratedCell83KRange_valid : seamIntegratedCell83KRange.Valid seamIntegratedP seamIntegratedKRange := by
  refine TransverseTaylorCell.valid_of_upper_rounding seamIntegratedPath83_valid ?_ ?_ ?_ <;> decide +kernel


theorem seamIntegratedCell83K0_growth {p : ℝ} (hp : seamIntegratedP.Contains p) {Y : Triple}
    (hY : ∀ i j,(seamIntegratedSpatialBox83 i j).Contains (Y i j))
    (hM : seamIntegratedMean.Contains (averageOffDiagonal Y))
    (hBox : ClosedCyclicBox ((((21/40:ℚ)):ℚ):ℝ) ((((7/10:ℚ)):ℚ):ℝ) ((((18/25:ℚ)):ℚ):ℝ) ((((91/100:ℚ)):ℚ):ℝ) Y) :
    tripleDeficit p ((((17111/12500:ℚ)):ℚ):ℝ) (orbitAverage Y)≤tripleDeficit p ((((17111/12500:ℚ)):ℚ):ℝ) Y := by
  have hp₂ : 2<p := (by norm_num [seamIntegratedP] : (2:ℝ)<seamIntegratedP.lo).trans_le hp.1
  apply TransverseTaylorCell.sound (c:=seamIntegratedCell83KRange) (P:=seamIntegratedP) (K:=seamIntegratedKRange)
    (by norm_num) seamIntegratedCell83KRange_valid hp (by norm_num [seamIntegratedKRange,RatInterval.Contains]) hp₂
    (by norm_num) (by norm_num) (by norm_num) hBox
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro i t ht r j
    change ((seamIntegratedPath83 i).bounds r j).Contains _
    rw [seamIntegratedPath83_geometry]
    have ht' : (transverseMeshInterval i).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(i.val:ℝ)/((1:ℕ):ℝ) := by positivity
    have right : ((i.val+1:ℕ):ℝ)/((1:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact transverseCoupledPathBlocks_contains hY hM ht' (left.trans ht.1) (ht.2.trans right) r j


theorem seamIntegratedCell83K1_growth {p : ℝ} (hp : seamIntegratedP.Contains p) {Y : Triple}
    (hY : ∀ i j,(seamIntegratedSpatialBox83 i j).Contains (Y i j))
    (hM : seamIntegratedMean.Contains (averageOffDiagonal Y))
    (hBox : ClosedCyclicBox ((((21/40:ℚ)):ℚ):ℝ) ((((7/10:ℚ)):ℚ):ℝ) ((((18/25:ℚ)):ℚ):ℝ) ((((91/100:ℚ)):ℚ):ℝ) Y) :
    tripleDeficit p ((((147/100:ℚ)):ℚ):ℝ) (orbitAverage Y)≤tripleDeficit p ((((147/100:ℚ)):ℚ):ℝ) Y := by
  have hp₂ : 2<p := (by norm_num [seamIntegratedP] : (2:ℝ)<seamIntegratedP.lo).trans_le hp.1
  apply TransverseTaylorCell.sound (c:=seamIntegratedCell83KRange) (P:=seamIntegratedP) (K:=seamIntegratedKRange)
    (by norm_num) seamIntegratedCell83KRange_valid hp (by norm_num [seamIntegratedKRange,RatInterval.Contains]) hp₂
    (by norm_num) (by norm_num) (by norm_num) hBox
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro i t ht r j
    change ((seamIntegratedPath83 i).bounds r j).Contains _
    rw [seamIntegratedPath83_geometry]
    have ht' : (transverseMeshInterval i).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(i.val:ℝ)/((1:ℕ):ℝ) := by positivity
    have right : ((i.val+1:ℕ):ℝ)/((1:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact transverseCoupledPathBlocks_contains hY hM ht' (left.trans ht.1) (ht.2.trans right) r j


private theorem seed83_matches :
    ∀ a b,seamIntegratedSpatialBox83 a b=(transverseMeanContractBox (seedBox 83) seamIntegratedMean) a b := by
  decide +kernel

theorem seed83_growth : SeedGrowth 83 := by
  intro p hp Y hY hM hBox j
  have hLeaf (a b : Fin 3) : (seamIntegratedSpatialBox83 a b).Contains (Y a b) := by
    rw [seed83_matches]
    exact transverseMeanContractBox_contains hY hM a b
  fin_cases j
  · exact seamIntegratedCell83K0_growth hp hLeaf hM hBox
  · exact seamIntegratedCell83K1_growth hp hLeaf hM hBox




end HlawkaSchatten.MiddlePrimal.HlawkaSeamTaylor375To398
end
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MiddlePrimal
open HlawkaSchatten.MiddlePrimal.HlawkaSeamTaylor375To398

private theorem seamPublicOrbit (Y : Triple) : orbitAverage Y=(fun i j => if j=i then (Y 0 0+Y 1 1+Y 2 2)/3 else (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6) := by
  funext i j
  exact orbitAverage_apply Y i j

private theorem seamPublicSeed_iff (code : Fin 512) (Y : Triple) :
    (∀ (i j : Fin 3),
      let lo : ℚ := if i=j then -(7/10:ℚ) else (18/25:ℚ)
      let hi : ℚ := if i=j then -(21/40:ℚ) else (91/100:ℚ)
      let mid := (lo+hi)/2
      if (code.val:ℕ).testBit (8-(i.val*3+j.val))
        then (mid:ℝ)≤Y i j ∧ Y i j≤(hi:ℝ)
        else (lo:ℝ)≤Y i j ∧ Y i j≤(mid:ℝ)) ↔
    (∀ i j,(seamTransverseGridCell ((21/40:ℚ)) ((7/10:ℚ)) ((18/25:ℚ)) ((91/100:ℚ)) code i j).Contains (Y i j)) := by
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

theorem solution (r : Fin 4) (p : ℝ) (Y : Fin 3 → Fin 3 → ℝ) :
    ((15/4:ℚ):ℝ)≤p → p≤((199/50:ℚ):ℝ) →
    (∀ i j, if i=j then -((7/10:ℚ):ℝ)≤Y i j ∧ Y i j≤-((21/40:ℚ):ℝ)
      else ((18/25:ℚ):ℝ)≤Y i j ∧ Y i j≤((91/100:ℚ):ℝ)) →
    (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6=((41/50:ℚ):ℝ) →
    (∀ (i j : Fin 3),
      let lo : ℚ := if i=j then -(7/10:ℚ) else (18/25:ℚ)
      let hi : ℚ := if i=j then -(21/40:ℚ) else (91/100:ℚ)
      let mid := (lo+hi)/2
      if ((32002391261 >>> (9*r.val)) % 512:ℕ).testBit (8-(i.val*3+j.val))
        then (mid:ℝ)≤Y i j ∧ Y i j≤(hi:ℝ)
        else (lo:ℝ)≤Y i j ∧ Y i j≤(mid:ℝ)) →
    (tripleDeficit p ((17111/12500:ℚ):ℝ) (fun i j => if j=i then (Y 0 0+Y 1 1+Y 2 2)/3 else (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6)≤tripleDeficit p ((17111/12500:ℚ):ℝ) Y) ∧
    (tripleDeficit p ((147/100:ℚ):ℝ) (fun i j => if j=i then (Y 0 0+Y 1 1+Y 2 2)/3 else (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6)≤tripleDeficit p ((147/100:ℚ):ℝ) Y) := by
  intro hlo hhi hBox hM hSeed
  have hp : seamIntegratedP.Contains p := ⟨hlo,hhi⟩
  have hmean : seamIntegratedMean.Contains (averageOffDiagonal Y) :=
    ⟨le_of_eq hM.symm,le_of_eq hM⟩
  rw [←seamPublicOrbit Y]
  fin_cases r
  · have hs : ∀ a b,(seedBox 80 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 80) Y).mp hSeed
    exact ⟨seed80_growth hp hs hmean hBox 0,seed80_growth hp hs hmean hBox 1⟩
  · have hs : ∀ a b,(seedBox 81 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 81) Y).mp hSeed
    exact ⟨seed81_growth hp hs hmean hBox 0,seed81_growth hp hs hmean hBox 1⟩
  · have hs : ∀ a b,(seedBox 82 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 82) Y).mp hSeed
    exact ⟨seed82_growth hp hs hmean hBox 0,seed82_growth hp hs hmean hBox 1⟩
  · have hs : ∀ a b,(seedBox 83 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 83) Y).mp hSeed
    exact ⟨seed83_growth hp hs hmean hBox 0,seed83_growth hp hs hmean hBox 1⟩

#print axioms solution

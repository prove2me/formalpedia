-- Prove2me | solution 1 for Hlawka350.curvature2g16
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:21:04.880148+00:00
-- url     : https://prove2.me/submissions/93ff60ca-cab0-4f04-8aa5-ccbee6477da3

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

open HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal.HlawkaSeamTaylor350To375Slice2

set_option maxRecDepth 14000
set_option maxHeartbeats 30000000
set_option Elab.async false

def seamIntegratedP : RatInterval := ⟨(7/2:ℚ),(15/4:ℚ)⟩
def seamIntegratedK (i : Fin 2) : RatInterval := RatInterval.point (![(3183/2500:ℚ),(693/500:ℚ)] i)
def seamIntegratedKRange : RatInterval := ⟨(3183/2500:ℚ),(693/500:ℚ)⟩
def seamIntegratedMean : RatInterval := ⟨(41/50:ℚ),(41/50:ℚ)⟩
def seamIntegratedDiagonal : RatInterval := ⟨(-14/25:ℚ),(-27/50:ℚ)⟩

def seedBox (i : Fin 104) : Fin 3 → Fin 3 → RatInterval :=
  seamTransverseGridCell ((21/40:ℚ)) ((7/10:ℚ)) ((18/25:ℚ)) ((91/100:ℚ)) (middleHessianRepresentative i)

abbrev SeedGrowth (i : Fin 104) := SeamIntegratedDiagGrowthOn ((21/40:ℚ)) ((7/10:ℚ)) ((18/25:ℚ)) ((91/100:ℚ))
  seamIntegratedP seamIntegratedMean seamIntegratedDiagonal seamIntegratedK (seedBox i)

end HlawkaSchatten.MiddlePrimal.HlawkaSeamTaylor350To375Slice2
end

section

open HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal.HlawkaSeamTaylor350To375Slice2

set_option maxRecDepth 14000
set_option maxHeartbeats 30000000
set_option Elab.async false


local instance : DecidableEq RatInterval :=
  fun x y => decidable_of_iff (x.lo=y.lo ∧ x.hi=y.hi) (by cases x; cases y; simp)


private def seamIntegratedPath96Step0 : TransverseBlockModel where
  bounds := ![![⟨(-721/1280:ℚ),(-69/128:ℚ)⟩,⟨(651/800:ℚ),(41/50:ℚ)⟩,⟨(651/800:ℚ),(41/50:ℚ)⟩],![⟨(2623/3200:ℚ),(1321/1600:ℚ)⟩,⟨(-721/1280:ℚ),(-69/128:ℚ)⟩,⟨(2623/3200:ℚ),(1321/1600:ℚ)⟩],![⟨(1641/6400:ℚ),(917/3200:ℚ)⟩,⟨(1603/6400:ℚ),(449/1600:ℚ)⟩,⟨(5227/3200:ℚ),(1053/640:ℚ)⟩],![⟨(2623/3200:ℚ),(1321/1600:ℚ)⟩,⟨(2623/3200:ℚ),(1321/1600:ℚ)⟩,⟨(-721/1280:ℚ),(-69/128:ℚ)⟩],![⟨(1641/6400:ℚ),(917/3200:ℚ)⟩,⟨(5227/3200:ℚ),(1053/640:ℚ)⟩,⟨(1603/6400:ℚ),(449/1600:ℚ)⟩],![⟨(2623/1600:ℚ),(1321/800:ℚ)⟩,⟨(1641/6400:ℚ),(917/3200:ℚ)⟩,⟨(1641/6400:ℚ),(917/3200:ℚ)⟩],![⟨(6887/6400:ℚ),(3559/3200:ℚ)⟩,⟨(6849/6400:ℚ),(177/160:ℚ)⟩,⟨(6849/6400:ℚ),(177/160:ℚ)⟩]]
  powers := ![⟨![⟨(985477479535,1150103496598),(1162036732511,1341338940340)⟩,⟨(4616802068819,4860920357169),(4751185057784,4992849592846)⟩,⟨(4616802068819,4860920357169),(4751185057784,4992849592846)⟩],![⟨(3391317585534,3957844084906),(3662429440054,4227542113553)⟩,⟨(6972030089698,7340683548619),(7066009901523,7425415813274)⟩,⟨(6972030089698,7340683548619),(7066009901523,7425415813274)⟩],⟨(10378500974849,10382786030561),(12381432855861,12410854801168)⟩⟩,⟨![⟨(4744398621122,4986193094914),(4874562364804,5113755061405)⟩,⟨(985477479535,1150103496598),(1162036732511,1341338940340)⟩,⟨(4744398621122,4986193094914),(4874562364804,5113755061405)⟩],![⟨(7061298106517,7421171505929),(7151052413038,7501951505550)⟩,⟨(3391317585534,3957844084906),(3662429440054,4227542113553)⟩,⟨(7061298106517,7421171505929),(7151052413038,7501951505550)⟩],⟨(10826752726531,10836312766992),(12838001097428,12873686685295)⟩⟩,⟨![⟨(60741047402,85359158448),(92166392718,125970180233)⟩,⟨(55632145139,78638898070),(85206719248,117069093156)⟩,⟨(55700465698431,62970110683257),(57130679593303,64704053624888)⟩],![⟨(923900202655,1298353373203),(1122364380367,1534012985753)⟩,⟨(886785758054,1253517272436),(1081984718717,1486584285171)⟩,⟨(20876312184135,23600946103587),(21104379889968,23902024933740)⟩],⟨(190620225086877,196966822014157),(247149373414614,256116077405791)⟩⟩,⟨![⟨(4744398621122,4986193094914),(4874562364804,5113755061405)⟩,⟨(4744398621122,4986193094914),(4874562364804,5113755061405)⟩,⟨(985477479535,1150103496598),(1162036732511,1341338940340)⟩],![⟨(7061298106517,7421171505929),(7151052413038,7501951505550)⟩,⟨(7061298106517,7421171505929),(7151052413038,7501951505550)⟩,⟨(3391317585534,3957844084906),(3662429440054,4227542113553)⟩],⟨(10826752726531,10836312766992),(12838001097428,12873686685295)⟩⟩,⟨![⟨(60741047402,85359158448),(92166392718,125970180233)⟩,⟨(55700465698431,62970110683257),(57130679593303,64704053624888)⟩,⟨(55632145139,78638898070),(85206719248,117069093156)⟩],![⟨(923900202655,1298353373203),(1122364380367,1534012985753)⟩,⟨(20876312184135,23600946103587),(21104379889968,23902024933740)⟩,⟨(886785758054,1253517272436),(1081984718717,1486584285171)⟩],⟨(190620225086877,196966822014157),(247149373414614,256116077405791)⟩⟩,⟨![⟨(56412335195488,63832764688600),(57855534099930,65584032295936)⟩,⟨(60741047402,85359158448),(92166392718,125970180233)⟩,⟨(60741047402,85359158448),(92166392718,125970180233)⟩],![⟨(20990242784757,23751281059239),(21218723126822,24053177357667)⟩,⟨(923900202655,1298353373203),(1122364380367,1534012985753)⟩,⟨(923900202655,1298353373203),(1122364380367,1534012985753)⟩],⟨(194836980421215,201372922225249),(252976318290570,262222313108215)⟩⟩,⟨![⟨(12926334242794,13165516713804),(14508517365979,14899357343359)⟩,⟨(12678421114465,12895166999054),(14239229604090,14603259876728)⟩,⟨(12678421114465,12895166999054),(14239229604090,14603259876728)⟩],![⟨(11162851915490,11369403785071),(11729162805961,12045130703311)⟩,⟨(11070590545439,11259849516965),(11635362694778,11932824311157)⟩,⟨(11070590545439,11259849516965),(11635362694778,11932824311157)⟩],⟨(99871650295630,102458298626735),(127306646851790,130956543130049)⟩⟩]
  eps := ![![(1629/100000:ℚ),(1629/100000:ℚ),(1/100:ℚ)],![(803/50000:ℚ),(1/100:ℚ),(803/50000:ℚ)],![(6877/100000:ℚ),(1173/100000:ℚ),(47/4000:ℚ)],![(1/100:ℚ),(803/50000:ℚ),(803/50000:ℚ)],![(1173/100000:ℚ),(6877/100000:ℚ),(47/4000:ℚ)],![(1169/100000:ℚ),(1169/100000:ℚ),(3401/50000:ℚ)],![(191/10000:ℚ),(191/10000:ℚ),(383/20000:ℚ)]]

private def seamIntegratedPath96Step1 : TransverseBlockModel where
  bounds := ![![⟨(-1813/3200:ℚ),(-861/1600:ℚ)⟩,⟨(323/400:ℚ),(2623/3200:ℚ)⟩,⟨(323/400:ℚ),(2623/3200:ℚ)⟩],![⟨(1311/1600:ℚ),(133/160:ℚ)⟩,⟨(-1813/3200:ℚ),(-861/1600:ℚ)⟩,⟨(1311/1600:ℚ),(133/160:ℚ)⟩],![⟨(809/3200:ℚ),(469/1600:ℚ)⟩,⟨(771/3200:ℚ),(9/32:ℚ)⟩,⟨(2603/1600:ℚ),(2641/1600:ℚ)⟩],![⟨(1311/1600:ℚ),(133/160:ℚ)⟩,⟨(1311/1600:ℚ),(133/160:ℚ)⟩,⟨(-1813/3200:ℚ),(-861/1600:ℚ)⟩],![⟨(809/3200:ℚ),(469/1600:ℚ)⟩,⟨(2603/1600:ℚ),(2641/1600:ℚ)⟩,⟨(771/3200:ℚ),(9/32:ℚ)⟩],![⟨(1311/800:ℚ),(133/80:ℚ)⟩,⟨(809/3200:ℚ),(469/1600:ℚ)⟩,⟨(809/3200:ℚ),(469/1600:ℚ)⟩],![⟨(3431/3200:ℚ),(1799/1600:ℚ)⟩,⟨(3393/3200:ℚ),(89/80:ℚ)⟩,⟨(3393/3200:ℚ),(89/80:ℚ)⟩]]
  powers := ![⟨![⟨(979065805886,1143118072148),(1187625042546,1368886341540)⟩,⟨(4485227655017,4731500153441),(4744398621122,4986193094914)⟩,⟨(4485227655017,4731500153441),(4744398621122,4986193094914)⟩],![⟨(3381002916511,3947523764600),(3699846404295,4264535545472)⟩,⟨(6878590083322,7256276055080),(7061298106517,7421171505929)⟩,⟨(6878590083322,7256276055080),(7061298106517,7421171505929)⟩],⟨(9912665287414,9913620852481),(12408118145986,12437901034845)⟩⟩,⟨![⟨(4737619295753,4979542938315),(5000273028776,5236737492291)⟩,⟨(979065805886,1143118072148),(1187625042546,1368886341540)⟩,⟨(4737619295753,4979542938315),(5000273028776,5236737492291)⟩],![⟨(7056587658572,7416928007562),(7236530586052,7578748363538)⟩,⟨(3381002916511,3947523764600),(3699846404295,4264535545472)⟩,⟨(7056587658572,7416928007562),(7236530586052,7578748363538)⟩],⟨(10791389921727,10800526119860),(13362700727940,13405810218324)⟩⟩,⟨![⟨(57609557224,81244674215),(100334022796,136359377584)⟩,⟨(48099603789,68653929398),(85920538781,117984201849)⟩,⟨(54921153374821,62026631359046),(57778926006802,65490992117085)⟩],![⟨(901358276234,1271152965403),(1167730181086,1587008636126)⟩,⟨(828576667523,1182650989790),(1086205329793,1491553366567)⟩,⟨(20750629594998,23435262613171),(21206677300646,24037247347983)⟩],⟨(186018747829977,192159961201292),(252379569520546,261596889175929)⟩⟩,⟨![⟨(4737619295753,4979542938315),(5000273028776,5236737492291)⟩,⟨(4737619295753,4979542938315),(5000273028776,5236737492291)⟩,⟨(979065805886,1143118072148),(1187625042546,1368886341540)⟩],![⟨(7056587658572,7416928007562),(7236530586052,7578748363538)⟩,⟨(7056587658572,7416928007562),(7236530586052,7578748363538)⟩,⟨(3381002916511,3947523764600),(3699846404295,4264535545472)⟩],⟨(10791389921727,10800526119860),(13362700727940,13405810218324)⟩⟩,⟨![⟨(57609557224,81244674215),(100334022796,136359377584)⟩,⟨(54921153374821,62026631359046),(57778926006802,65490992117085)⟩,⟨(48099603789,68653929398),(85920538781,117984201849)⟩],![⟨(901358276234,1271152965403),(1167730181086,1587008636126)⟩,⟨(20750629594998,23435262613171),(21206677300646,24037247347983)⟩,⟨(828576667523,1182650989790),(1086205329793,1491553366567)⟩],⟨(186018747829977,192159961201292),(252379569520546,261596889175929)⟩⟩,⟨![⟨(56337097262255,63741553322190),(59246921473463,67275386643024)⟩,⟨(57609557224,81244674215),(100334022796,136359377584)⟩,⟨(57609557224,81244674215),(100334022796,136359377584)⟩],![⟨(20978240358872,23735437064074),(21435937443052,24340690514747)⟩,⟨(901358276234,1271152965403),(1167730181086,1587008636126)⟩,⟨(901358276234,1271152965403),(1167730181086,1587008636126)⟩],⟨(194355714544883,200869992077381),(264358944834826,274154996543936)⟩⟩,⟨![⟨(12762847766914,12987192386052),(15072633266236,15520900957479)⟩,⟨(12274917577344,12455955699680),(14522790377579,14915062367142)⟩,⟨(12274917577344,12455955699680),(14522790377579,14915062367142)⟩],![⟨(11102124918540,11297277444995),(11922484624607,12277065311483)⟩,⟨(10918194381751,11079222706196),(11734106604785,12051054052482)⟩,⟨(10918194381751,11079222706196),(11734106604785,12051054052482)⟩],⟨(95570837126290,97998153890951),(133529711111674,137430881027189)⟩⟩]
  eps := ![![(2153/100000:ℚ),(2153/100000:ℚ),(1/100:ℚ)],![(1059/50000:ℚ),(1/100:ℚ),(1059/50000:ℚ)],![(2311/25000:ℚ),(899/50000:ℚ),(901/50000:ℚ)],![(1/100:ℚ),(1059/50000:ℚ),(1059/50000:ℚ)],![(899/50000:ℚ),(2311/25000:ℚ),(901/50000:ℚ)],![(357/20000:ℚ),(357/20000:ℚ),(2261/25000:ℚ)],![(1379/50000:ℚ),(1379/50000:ℚ),(2773/100000:ℚ)]]

private def seamIntegratedPath96Step2 : TransverseBlockModel where
  bounds := ![![⟨(-3647/6400:ℚ),(-1719/3200:ℚ)⟩,⟨(641/800:ℚ),(1311/1600:ℚ)⟩,⟨(641/800:ℚ),(1311/1600:ℚ)⟩],![⟨(2621/3200:ℚ),(1339/1600:ℚ)⟩,⟨(-3647/6400:ℚ),(-1719/3200:ℚ)⟩,⟨(2621/3200:ℚ),(1339/1600:ℚ)⟩],![⟨(319/1280:ℚ),(959/3200:ℚ)⟩,⟨(1481/6400:ℚ),(451/1600:ℚ)⟩,⟨(1037/640:ℚ),(5299/3200:ℚ)⟩],![⟨(2621/3200:ℚ),(1339/1600:ℚ)⟩,⟨(2621/3200:ℚ),(1339/1600:ℚ)⟩,⟨(-3647/6400:ℚ),(-1719/3200:ℚ)⟩],![⟨(319/1280:ℚ),(959/3200:ℚ)⟩,⟨(1037/640:ℚ),(5299/3200:ℚ)⟩,⟨(1481/6400:ℚ),(451/1600:ℚ)⟩],![⟨(2621/1600:ℚ),(1339/800:ℚ)⟩,⟨(319/1280:ℚ),(959/3200:ℚ)⟩,⟨(319/1280:ℚ),(959/3200:ℚ)⟩],![⟨(6837/6400:ℚ),(3637/3200:ℚ)⟩,⟨(6723/6400:ℚ),(179/160:ℚ)⟩,⟨(6723/6400:ℚ),(179/160:ℚ)⟩]]
  powers := ![⟨![⟨(972684776713,1136163005859),(1213624150175,1396835495940)⟩,⟨(4356424175787,4604560131478),(4737619295753,4979542938315)⟩,⟨(4356424175787,4604560131478),(4737619295753,4979542938315)⟩],![⟨(3370701716047,3937212430209),(3737426248018,4301636256930)⟩,⟨(6785690923903,7172194587107),(7056587658572,7416928007562)⟩,⟨(6785690923903,7172194587107),(7056587658572,7416928007562)⟩],⟨(9461226806256,9466986706674),(12435605369867,12465760724897)⟩⟩,⟨![⟨(4730847076933,4972899119423),(5128344940689,5361818147112)⟩,⟨(972684776713,1136163005859),(1213624150175,1396835495940)⟩,⟨(4730847076933,4972899119423),(5128344940689,5361818147112)⟩],![⟨(7051878557817,7412685318328),(7322443681660,7655805502086)⟩,⟨(3370701716047,3937212430209),(3737426248018,4301636256930)⟩,⟨(7051878557817,7412685318328),(7322443681660,7655805502086)⟩],⟨(10756154605278,10764869785046),(13905170831531,13956199753920)⟩⟩,⟨![⟨(54598118310,77273840461),(109020296337,147346627807)⟩,⟨(41343435957,59609131726),(86638733900,118904408627)⟩,⟨(54149660540798,61093560176431),(58432409375373,66284926565328)⟩],![⟨(879055404733,1244145205025),(1213864192589,1640600891751)⟩,⟨(772069502860,1113172904714),(1090432981090,1496527972236)⟩,⟨(20625200240578,23270079617570),(21309139465040,24172796564606)⟩],⟨(181514209938263,187455646018520),(257705764723219,267179597097293)⟩⟩,⟨![⟨(4730847076933,4972899119423),(5128344940689,5361818147112)⟩,⟨(4730847076933,4972899119423),(5128344940689,5361818147112)⟩,⟨(972684776713,1136163005859),(1213624150175,1396835495940)⟩],![⟨(7051878557817,7412685318328),(7322443681660,7655805502086)⟩,⟨(7051878557817,7412685318328),(7322443681660,7655805502086)⟩,⟨(3370701716047,3937212430209),(3737426248018,4301636256930)⟩],⟨(10756154605278,10764869785046),(13905170831531,13956199753920)⟩⟩,⟨![⟨(54598118310,77273840461),(109020296337,147346627807)⟩,⟨(54149660540798,61093560176431),(58432409375373,66284926565328)⟩,⟨(41343435957,59609131726),(86638733900,118904408627)⟩],![⟨(879055404733,1244145205025),(1213864192589,1640600891751)⟩,⟨(20625200240578,23270079617570),(21309139465040,24172796564606)⟩,⟨(772069502860,1113172904714),(1090432981090,1496527972236)⟩],⟨(181514209938263,187455646018520),(257705764723219,267179597097293)⟩⟩,⟨![⟨(56261931031992,63650437569724),(60662047540970,68998510028982)⟩,⟨(54598118310,77273840461),(109020296337,147346627807)⟩,⟨(54598118310,77273840461),(109020296337,147346627807)⟩],![⟨(20966240221562,23719597600297),(21653887943874,24629666571227)⟩,⟨(879055404733,1244145205025),(1213864192589,1640600891751)⟩,⟨(879055404733,1244145205025),(1213864192589,1640600891751)⟩],⟨(193876783085034,200369515166787),(276174738499381,286547818482154)⟩⟩,⟨![⟨(12600843585860,12810645758232),(15652244726300,16161250438849)⟩,⟨(11880671298174,12027815697242),(14810361839948,15231719424896)⟩,⟨(11880671298174,12027815697242),(14810361839948,15231719424896)⟩],![⟨(11041508442977,11225347917042),(12116857045002,12510893144099)⟩,⟨(10766503995570,10899849218305),(11833128276354,12169783005442)⟩,⟨(10766503995570,10899849218305),(11833128276354,12169783005442)⟩],⟨(91435377445043,93711590595076),(140022804726314,144189725303489)⟩⟩]
  eps := ![![(2679/100000:ℚ),(2679/100000:ℚ),(361/25000:ℚ)],![(657/25000:ℚ),(1389/100000:ℚ),(657/25000:ℚ)],![(2327/20000:ℚ),(1211/50000:ℚ),(2431/100000:ℚ)],![(1389/100000:ℚ),(657/25000:ℚ),(657/25000:ℚ)],![(1211/50000:ℚ),(2327/20000:ℚ),(2431/100000:ℚ)],![(1199/50000:ℚ),(1199/50000:ℚ),(11261/100000:ℚ)],![(721/20000:ℚ),(721/20000:ℚ),(727/20000:ℚ)]]

private def seamIntegratedPath96Step3 : TransverseBlockModel where
  bounds := ![![⟨(-917/1600:ℚ),(-429/800:ℚ)⟩,⟨(159/200:ℚ),(2621/3200:ℚ)⟩,⟨(159/200:ℚ),(2621/3200:ℚ)⟩],![⟨(131/160:ℚ),(337/400:ℚ)⟩,⟨(-917/1600:ℚ),(-429/800:ℚ)⟩,⟨(131/160:ℚ),(337/400:ℚ)⟩],![⟨(393/1600:ℚ),(49/160:ℚ)⟩,⟨(71/320:ℚ),(113/400:ℚ)⟩,⟨(1291/800:ℚ),(1329/800:ℚ)⟩],![⟨(131/160:ℚ),(337/400:ℚ)⟩,⟨(131/160:ℚ),(337/400:ℚ)⟩,⟨(-917/1600:ℚ),(-429/800:ℚ)⟩],![⟨(393/1600:ℚ),(49/160:ℚ)⟩,⟨(1291/800:ℚ),(1329/800:ℚ)⟩,⟨(71/320:ℚ),(113/400:ℚ)⟩],![⟨(131/80:ℚ),(337/200:ℚ)⟩,⟨(393/1600:ℚ),(49/160:ℚ)⟩,⟨(393/1600:ℚ),(49/160:ℚ)⟩],![⟨(1703/1600:ℚ),(919/800:ℚ)⟩,⟨(333/320:ℚ),(9/8:ℚ)⟩,⟨(333/320:ℚ),(9/8:ℚ)⟩]]
  powers := ![⟨![⟨(966334298649,1129238218430),(1240038227908,1425189898711)⟩,⟨(4230354208407,4480071552534),(4730847076933,4972899119423)⟩,⟨(4230354208407,4480071552534),(4730847076933,4972899119423)⟩],![⟨(3360413990013,3926910089571),(3775168736240,4338843938614)⟩,⟨(6693333663079,7088440413802),(7051878557817,7412685318328)⟩,⟨(6693333663079,7088440413802),(7051878557817,7412685318328)⟩],⟨(9027846300205,9037998038947),(12463903223126,12494442743559)⟩⟩,⟨![⟨(4724081959919,4966261634613),(5258806133447,5489018359539)⟩,⟨(966334298649,1129238218430),(1240038227908,1425189898711)⟩,⟨(4724081959919,4966261634613),(5258806133447,5489018359539)⟩],![⟨(7047170804379,7408443438382),(7408790967179,7733122044978)⟩,⟨(3360413990013,3926910089571),(3775168736240,4338843938614)⟩,⟨(7047170804379,7408443438382),(7408790967179,7733122044978)⟩],⟨(10721046297562,10729343267349),(14465890171501,14525355704873)⟩⟩,⟨![⟨(51703760231,73443605143),(118245702327,158952125922)⟩,⟨(35310705030,51449279401),(87361321634,119829730492)⟩,⟨(53385939930703,60170823773974),(59091155001862,67085896420686)⟩],![⟨(856992445363,1217331476162),(1260762173927,1694783183498)⟩,⟨(717281530498,1045111329205),(1094667668701,1501508096050)⟩,⟨(20500024633177,23105397622788),(21411766118661,24308672321184)⟩],⟨(177104673750170,182851802034682),(263129508367051,272865868989102)⟩⟩,⟨![⟨(4724081959919,4966261634613),(5258806133447,5489018359539)⟩,⟨(4724081959919,4966261634613),(5258806133447,5489018359539)⟩,⟨(966334298649,1129238218430),(1240038227908,1425189898711)⟩],![⟨(7047170804379,7408443438382),(7408790967179,7733122044978)⟩,⟨(7047170804379,7408443438382),(7408790967179,7733122044978)⟩,⟨(3360413990013,3926910089571),(3775168736240,4338843938614)⟩],⟨(10721046297562,10729343267349),(14465890171501,14525355704873)⟩⟩,⟨![⟨(51703760231,73443605143),(118245702327,158952125922)⟩,⟨(53385939930703,60170823773974),(59091155001862,67085896420686)⟩,⟨(35310705030,51449279401),(87361321634,119829730492)⟩],![⟨(856992445363,1217331476162),(1260762173927,1694783183498)⟩,⟨(20500024633177,23105397622788),(21411766118661,24308672321184)⟩,⟨(717281530498,1045111329205),(1094667668701,1501508096050)⟩],⟨(177104673750170,182851802034682),(263129508367051,272865868989102)⟩⟩,⟨![⟨(56186836463684,63559417367397),(62101153665376,70753779618093)⟩,⟨(51703760231,73443605143),(118245702327,158952125922)⟩,⟨(51703760231,73443605143),(118245702327,158952125922)⟩],![⟨(20954242373263,23703762668339),(21872572150982,24920103062665)⟩,⟨(856992445363,1217331476162),(1260762173927,1694783183498)⟩,⟨(856992445363,1217331476162),(1260762173927,1694783183498)⟩],⟨(193400145338994,199871448794320),(288437234566334,299415387337376)⟩⟩,⟨![⟨(12440313606460,12635865511786),(16247604368016,16820763956997)⟩,⟨(11495553663481,11610567748505),(15101977836473,15553278877793)⟩,⟨(11495553663481,11610567748505),(15101977836473,15553278877793)⟩],![⟨(10981002690681,11153615380882),(12312274418935,12746609105178)⟩,⟨(10615522686113,10721731979249),(11932426932521,12289010471343)⟩,⟨(10615522686113,10721731979249),(11932426932521,12289010471343)⟩],⟨(87459899977173,89592884770177),(146795921351838,151243764267497)⟩⟩]
  eps := ![![(3207/100000:ℚ),(3207/100000:ℚ),(77/4000:ℚ)],![(1567/50000:ℚ),(923/50000:ℚ),(1567/50000:ℚ)],![(3513/25000:ℚ),(3047/100000:ℚ),(1531/50000:ℚ)],![(923/50000:ℚ),(1567/50000:ℚ),(1567/50000:ℚ)],![(3047/100000:ℚ),(3513/25000:ℚ),(1531/50000:ℚ)],![(1503/50000:ℚ),(1503/50000:ℚ),(6727/50000:ℚ)],![(89/2000:ℚ),(89/2000:ℚ),(4499/100000:ℚ)]]

private def seamIntegratedPath96Step4 : TransverseBlockModel where
  bounds := ![![⟨(-3689/6400:ℚ),(-1713/3200:ℚ)⟩,⟨(631/800:ℚ),(131/160:ℚ)⟩,⟨(631/800:ℚ),(131/160:ℚ)⟩],![⟨(2619/3200:ℚ),(1357/1600:ℚ)⟩,⟨(-3689/6400:ℚ),(-1713/3200:ℚ)⟩,⟨(2619/3200:ℚ),(1357/1600:ℚ)⟩],![⟨(1549/6400:ℚ),(1001/3200:ℚ)⟩,⟨(1359/6400:ℚ),(453/1600:ℚ)⟩,⟨(5143/3200:ℚ),(5333/3200:ℚ)⟩],![⟨(2619/3200:ℚ),(1357/1600:ℚ)⟩,⟨(2619/3200:ℚ),(1357/1600:ℚ)⟩,⟨(-3689/6400:ℚ),(-1713/3200:ℚ)⟩],![⟨(1549/6400:ℚ),(1001/3200:ℚ)⟩,⟨(5143/3200:ℚ),(5333/3200:ℚ)⟩,⟨(1359/6400:ℚ),(453/1600:ℚ)⟩],![⟨(2619/1600:ℚ),(1357/800:ℚ)⟩,⟨(1549/6400:ℚ),(1001/3200:ℚ)⟩,⟨(1549/6400:ℚ),(1001/3200:ℚ)⟩],![⟨(6787/6400:ℚ),(743/640:ℚ)⟩,⟨(6597/6400:ℚ),(181/160:ℚ)⟩,⟨(6597/6400:ℚ),(181/160:ℚ)⟩]]
  powers := ![⟨![⟨(960014278449,1122343630634),(1266871466313,1453953055104)⟩,⟨(4106980548448,4358005789731),(4724081959919,4966261634613)⟩,⟨(4106980548448,4358005789731),(4724081959919,4966261634613)⟩],![⟨(3350139744296,3916616750544),(3813073635666,4376158283868)⟩,⟨(6601519362789,7005014819200),(7047170804379,7408443438382)⟩,⟨(6601519362789,7005014819200),(7047170804379,7408443438382)⟩],⟨(8611916060015,8626069983471),(12493020505069,12523956070560)⟩⟩,⟨![⟨(4717323939971,4959630480260),(5391684781625,5618359535059)⟩,⟨(960014278449,1122343630634),(1266871466313,1453953055104)⟩,⟨(4717323939971,4959630480260),(5391684781625,5618359535059)⟩],![⟨(7042464398388,7404202367878),(7495571716057,7810697124791)⟩,⟨(3350139744296,3916616750544),(3813073635666,4376158283868)⟩,⟨(7042464398388,7404202367878),(7495571716057,7810697124791)⟩],⟨(10686064520611,10693946073302),(15045347130295,15113788763394)⟩⟩,⟨![⟨(48923544511,69750938146),(128031069053,171196289301)⟩,⟨(29950085069,44120272858),(88088319043,120760184466)⟩,⟨(52629944374497,59258349012748),(59755188229737,67893941229268)⟩],![⟨(835170270931,1190713193177),(1308419998698,1749549154573)⟩,⟨(664230930148,978496381853),(1098909388732,1506493731903)⟩,⟨(20375103288221,22941217137394),(21514556998288,24444874356344)⟩],⟨(172788243426344,178346399967146),(268652371569956,278657396486239)⟩⟩,⟨![⟨(4717323939971,4959630480260),(5391684781625,5618359535059)⟩,⟨(4717323939971,4959630480260),(5391684781625,5618359535059)⟩,⟨(960014278449,1122343630634),(1266871466313,1453953055104)⟩],![⟨(7042464398388,7404202367878),(7495571716057,7810697124791)⟩,⟨(7042464398388,7404202367878),(7495571716057,7810697124791)⟩,⟨(3350139744296,3916616750544),(3813073635666,4376158283868)⟩],⟨(10686064520611,10693946073302),(15045347130295,15113788763394)⟩⟩,⟨![⟨(48923544511,69750938146),(128031069053,171196289301)⟩,⟨(52629944374497,59258349012748),(59755188229737,67893941229268)⟩,⟨(29950085069,44120272858),(88088319043,120760184466)⟩],![⟨(835170270931,1190713193177),(1308419998698,1749549154573)⟩,⟨(20375103288221,22941217137394),(21514556998288,24444874356344)⟩,⟨(664230930148,978496381853),(1098909388732,1506493731903)⟩],⟨(172788243426344,178346399967146),(268652371569956,278657396486239)⟩⟩,⟨![⟨(56111813516322,63468492651421),(63564482022128,72541574480765)⟩,⟨(48923544511,69750938146),(128031069053,171196289301)⟩,⟨(48923544511,69750938146),(128031069053,171196289301)⟩],![⟨(20942246814410,23687932268632),(22091987610930,25211997545244)⟩,⟨(835170270931,1190713193177),(1308419998698,1749549154573)⟩,⟨(835170270931,1190713193177),(1308419998698,1749549154573)⟩],⟨(192925761141773,199375750827474),(301160299047291,312772675755433)⟩⟩,⟨![⟨(12281249750327,12462840359152),(16858966171345,17499802573635)⟩,⟨(11119436660996,11204033865575),(15397672307102,15879788754452)⟩,⟨(11119436660996,11204033865575),(15397672307102,15879788754452)⟩],![⟨(10920607864644,11082080017006),(12508731188323,12984208166596)⟩,⟨(10465253799301,10544873949460),(12032001802808,12408735756356)⟩,⟨(10465253799301,10544873949460),(12032001802808,12408735756356)⟩],⟨(83639170660633,85636461651479),(153859352579513,158604011016842)⟩⟩]
  eps := ![![(3737/100000:ℚ),(3737/100000:ℚ),(2409/100000:ℚ)],![(1819/50000:ℚ),(23/1000:ℚ),(1819/50000:ℚ)],![(8247/50000:ℚ),(3671/100000:ℚ),(1847/50000:ℚ)],![(23/1000:ℚ),(1819/50000:ℚ),(1819/50000:ℚ)],![(3671/100000:ℚ),(8247/50000:ℚ),(1847/50000:ℚ)],![(361/10000:ℚ),(361/10000:ℚ),(1953/12500:ℚ)],![(5293/100000:ℚ),(5293/100000:ℚ),(2683/50000:ℚ)]]

private def seamIntegratedPath96Step5 : TransverseBlockModel where
  bounds := ![![⟨(-371/640:ℚ),(-171/320:ℚ)⟩,⟨(313/400:ℚ),(2619/3200:ℚ)⟩,⟨(313/400:ℚ),(2619/3200:ℚ)⟩],![⟨(1309/1600:ℚ),(683/800:ℚ)⟩,⟨(-371/640:ℚ),(-171/320:ℚ)⟩,⟨(1309/1600:ℚ),(683/800:ℚ)⟩],![⟨(763/3200:ℚ),(511/1600:ℚ)⟩,⟨(649/3200:ℚ),(227/800:ℚ)⟩,⟨(2561/1600:ℚ),(107/64:ℚ)⟩],![⟨(1309/1600:ℚ),(683/800:ℚ)⟩,⟨(1309/1600:ℚ),(683/800:ℚ)⟩,⟨(-371/640:ℚ),(-171/320:ℚ)⟩],![⟨(763/3200:ℚ),(511/1600:ℚ)⟩,⟨(2561/1600:ℚ),(107/64:ℚ)⟩,⟨(649/3200:ℚ),(227/800:ℚ)⟩],![⟨(1309/800:ℚ),(683/400:ℚ)⟩,⟨(763/3200:ℚ),(511/1600:ℚ)⟩,⟨(763/3200:ℚ),(511/1600:ℚ)⟩],![⟨(3381/3200:ℚ),(1877/1600:ℚ)⟩,⟨(3267/3200:ℚ),(91/80:ℚ)⟩,⟨(3267/3200:ℚ),(91/80:ℚ)⟩]]
  powers := ![⟨![⟨(953724622990,1115479163308),(1294128073991,1483128480417)⟩,⟨(3986266210207,4238334328498),(4717323939971,4959630480260)⟩,⟨(3986266210207,4238334328498),(4717323939971,4959630480260)⟩],![⟨(3339878984792,3906332421007),(3851140714664,4413578988661)⟩,⟨(6510249095461,6921919102570),(7042464398388,7404202367878)⟩,⟨(6510249095461,6921919102570),(7042464398388,7404202367878)⟩],⟨(8212844634682,8230633014307),(12522966120306,12554309794819)⟩⟩,⟨![⟨(4710573012349,4953005652740),(5527009201238,5749863150738)⟩,⟨(953724622990,1115479163308),(1294128073991,1483128480417)⟩,⟨(4710573012349,4953005652740),(5527009201238,5749863150738)⟩],![⟨(7037759339972,7399962106970),(7582785207781,7888529882745)⟩,⟨(3339878984792,3906332421007),(3851140714664,4413578988661)⟩,⟨(7037759339972,7399962106970),(7582785207781,7888529882745)⟩],⟨(10651208798099,10658677711153),(15644039837625,15722020042613)⟩⟩,⟨![⟨(46254564746,66192831444),(138397562270,184099755269)⟩,⟨(25211877847,37569162579),(88819743213,121695787591)⟩,⟨(51881626797953,58356062976552),(60424534443018,68709100632144)⟩],![⟨(813589770353,1164291801819),(1356833649593,1804892649326)⟩,⟨(612936885638,913360188594),(1103158137299,1511484873706)⟩,⟨(20250436724287,22777538672552),(21617511841959,24581402409754)⟩],⟨(168563064198263,173937454853970),(274275947457244,284555895301650)⟩⟩,⟨![⟨(4710573012349,4953005652740),(5527009201238,5749863150738)⟩,⟨(4710573012349,4953005652740),(5527009201238,5749863150738)⟩,⟨(953724622990,1115479163308),(1294128073991,1483128480417)⟩],![⟨(7037759339972,7399962106970),(7582785207781,7888529882745)⟩,⟨(7037759339972,7399962106970),(7582785207781,7888529882745)⟩,⟨(3339878984792,3906332421007),(3851140714664,4413578988661)⟩],⟨(10651208798099,10658677711153),(15644039837625,15722020042613)⟩⟩,⟨![⟨(46254564746,66192831444),(138397562270,184099755269)⟩,⟨(51881626797953,58356062976552),(60424534443018,68709100632144)⟩,⟨(25211877847,37569162579),(88819743213,121695787591)⟩],![⟨(813589770353,1164291801819),(1356833649593,1804892649326)⟩,⟨(20250436724287,22777538672552),(21617511841959,24581402409754)⟩,⟨(612936885638,913360188594),(1103158137299,1511484873706)⟩],⟨(168563064198263,173937454853970),(274275947457244,284555895301650)⟩⟩,⟨![⟨(56036862148906,63377663358024),(65052275596481,74362275590344)⟩,⟨(46254564746,66192831444),(138397562270,184099755269)⟩,⟨(46254564746,66192831444),(138397562270,184099755269)⟩],![⟨(20930253545442,23672106401610),(22312131894721,25505347595454)⟩,⟨(813589770353,1164291801819),(1356833649593,1804892649326)⟩,⟨(813589770353,1164291801819),(1356833649593,1804892649326)⟩],⟨(192453590864379,198882379698529),(314358134453888,326635027152354)⟩⟩,⟨![⟨(12123643953884,12291559043794),(17486585467144,18198730234960)⟩,⟨(10752192882498,10808037318856),(15697479286193,16211297284029)⟩,⟨(10752192882498,10808037318856),(15697479286193,16211297284029)⟩],![⟨(10860324168977,11010742006735),(12706221882845,13223685366474)⟩,⟨(10315700728873,10369278124586),(12131852123129,12528958171451)⟩,⟨(10315700728873,10369278124586),(12131852123129,12528958171451)⟩],⟨(79968090212888,81836892949414),(161223694461639,166281810746995)⟩⟩]
  eps := ![![(4269/100000:ℚ),(4269/100000:ℚ),(1449/50000:ℚ)],![(4139/100000:ℚ),(2751/100000:ℚ),(4139/100000:ℚ)],![(18961/100000:ℚ),(537/12500:ℚ),(4327/100000:ℚ)],![(2751/100000:ℚ),(4139/100000:ℚ),(4139/100000:ℚ)],![(537/12500:ℚ),(18961/100000:ℚ),(4327/100000:ℚ)],![(421/10000:ℚ),(421/10000:ℚ),(17771/100000:ℚ)],![(3067/50000:ℚ),(3067/50000:ℚ),(1559/25000:ℚ)]]

private def seamIntegratedPath96Step6 : TransverseBlockModel where
  bounds := ![![⟨(-3731/6400:ℚ),(-1707/3200:ℚ)⟩,⟨(621/800:ℚ),(1309/1600:ℚ)⟩,⟨(621/800:ℚ),(1309/1600:ℚ)⟩],![⟨(2617/3200:ℚ),(55/64:ℚ)⟩,⟨(-3731/6400:ℚ),(-1707/3200:ℚ)⟩,⟨(2617/3200:ℚ),(55/64:ℚ)⟩],![⟨(1503/6400:ℚ),(1043/3200:ℚ)⟩,⟨(1237/6400:ℚ),(91/320:ℚ)⟩,⟨(5101/3200:ℚ),(5367/3200:ℚ)⟩],![⟨(2617/3200:ℚ),(55/64:ℚ)⟩,⟨(2617/3200:ℚ),(55/64:ℚ)⟩,⟨(-3731/6400:ℚ),(-1707/3200:ℚ)⟩],![⟨(1503/6400:ℚ),(1043/3200:ℚ)⟩,⟨(5101/3200:ℚ),(5367/3200:ℚ)⟩,⟨(1237/6400:ℚ),(91/320:ℚ)⟩],![⟨(2617/1600:ℚ),(55/32:ℚ)⟩,⟨(1503/6400:ℚ),(1043/3200:ℚ)⟩,⟨(1503/6400:ℚ),(1043/3200:ℚ)⟩],![⟨(6737/6400:ℚ),(3793/3200:ℚ)⟩,⟨(6471/6400:ℚ),(183/160:ℚ)⟩,⟨(6471/6400:ℚ),(183/160:ℚ)⟩]]
  powers := ![⟨![⟨(947465239272,1108644737364),(1321812277549,1512719699969)⟩,⟨(3868174427132,4121028767018),(4710573012349,4953005652740)⟩,⟨(3868174427132,4121028767018),(4710573012349,4953005652740)⟩],![⟨(3329631717414,3896057108860),(3889369743244,4451105751545)⟩,⟨(6419523944199,6839154578717),(7037759339972,7399962106970)⟩,⟨(6419523944199,6839154578717),(7037759339972,7399962106970)⟩],⟨(7830056515735,7851132655880),(12553749080405,12585513116179)⟩⟩,⟨![⟨(4703829172314,4946387148430),(5664807849500,5883550754980)⟩,⟨(947465239272,1108644737364),(1321812277549,1512719699969)⟩,⟨(4703829172314,4946387148430),(5664807849500,5883550754980)⟩],![⟨(7033055629260,7395722655813),(7670430727786,7966619468561)⟩,⟨(3329631717414,3896057108860),(3889369743244,4451105751545)⟩,⟨(7033055629260,7395722655813),(7670430727786,7966619468561)⟩],⟨(10616478655338,10623537690866),(16262476299416,16350581219057)⟩⟩,⟨![⟨(43693946718,62766299258),(149366683417,197683378785)⟩,⟨(21048030827,31744174643),(89555611259,122636556925)⟩,⟨(51140940222854,57463892972149),(61099219066217,69531414365272)⟩],![⟨(792251849203,1138068780408),(1405999213311,1860807702857)⟩,⟨(563419689405,849737116162),(1107413910528,1516481515393)⟩,⟨(20126025463139,22614362742041),(21720630388963,24718256222118)⟩],⟨(164427321628974,169623025239591),(280001851397317,290563105490830)⟩⟩,⟨![⟨(4703829172314,4946387148430),(5664807849500,5883550754980)⟩,⟨(4703829172314,4946387148430),(5664807849500,5883550754980)⟩,⟨(947465239272,1108644737364),(1321812277549,1512719699969)⟩],![⟨(7033055629260,7395722655813),(7670430727786,7966619468561)⟩,⟨(7033055629260,7395722655813),(7670430727786,7966619468561)⟩,⟨(3329631717414,3896057108860),(3889369743244,4451105751545)⟩],⟨(10616478655338,10623537690866),(16262476299416,16350581219057)⟩⟩,⟨![⟨(43693946718,62766299258),(149366683417,197683378785)⟩,⟨(51140940222854,57463892972149),(61099219066217,69531414365272)⟩,⟨(21048030827,31744174643),(89555611259,122636556925)⟩],![⟨(792251849203,1138068780408),(1405999213311,1860807702857)⟩,⟨(20126025463139,22614362742041),(21720630388963,24718256222118)⟩,⟨(563419689405,849737116162),(1107413910528,1516481515393)⟩],⟨(164427321628974,169623025239591),(280001851397317,290563105490830)⟩⟩,⟨![⟨(55961982320443,63286929423456),(66564778180811,76216265819950)⟩,⟨(43693946718,62766299258),(149366683417,197683378785)⟩,⟨(43693946718,62766299258),(149366683417,197683378785)⟩],![⟨(20918262566796,23656285067705),(22533002597404,25800150809796)⟩,⟨(792251849203,1138068780408),(1405999213311,1860807702857)⟩,⟨(792251849203,1138068780408),(1405999213311,1860807702857)⟩],⟨(191983595412097,198391294402643),(328045285627270,341018162323430)⟩⟩,⟨![⟨(11967488168391,12122010340233),(18130718930051,18917913764049)⟩,⟨(10393695526687,10422402640047),(16001432902251,16547852895941)⟩,⟨(10393695526687,10422402640047),(16001432902251,16547852895941)⟩],![⟨(10800151808924,10939601532230),(12904741117650,13465035807623)⟩,⟨(10166866917537,10194947536251),(12231977135705,12649677032342)⟩,⟨(10166866917537,10194947536251),(12231977135705,12649677032342)⟩],⟨(76441691719835,78188894147093),(168899854124334,174288848161982)⟩⟩]
  eps := ![![(4803/100000:ℚ),(4803/100000:ℚ),(3391/100000:ℚ)],![(4637/100000:ℚ),(3199/100000:ℚ),(4637/100000:ℚ)],![(21453/100000:ℚ),(4921/100000:ℚ),(4963/100000:ℚ)],![(3199/100000:ℚ),(4637/100000:ℚ),(4637/100000:ℚ)],![(4921/100000:ℚ),(21453/100000:ℚ),(4963/100000:ℚ)],![(2403/50000:ℚ),(2403/50000:ℚ),(3979/20000:ℚ)],![(3487/50000:ℚ),(3487/50000:ℚ),(7109/100000:ℚ)]]

private def seamIntegratedPath96Step7 : TransverseBlockModel where
  bounds := ![![⟨(-469/800:ℚ),(-213/400:ℚ)⟩,⟨(77/100:ℚ),(2617/3200:ℚ)⟩,⟨(77/100:ℚ),(2617/3200:ℚ)⟩],![⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(-469/800:ℚ),(-213/400:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩],![⟨(37/160:ℚ),(133/400:ℚ)⟩,⟨(147/800:ℚ),(57/200:ℚ)⟩,⟨(127/80:ℚ),(673/400:ℚ)⟩],![⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(-469/800:ℚ),(-213/400:ℚ)⟩],![⟨(37/160:ℚ),(133/400:ℚ)⟩,⟨(127/80:ℚ),(673/400:ℚ)⟩,⟨(147/800:ℚ),(57/200:ℚ)⟩],![⟨(327/200:ℚ),(173/100:ℚ)⟩,⟨(37/160:ℚ),(133/400:ℚ)⟩,⟨(37/160:ℚ),(133/400:ℚ)⟩],![⟨(839/800:ℚ),(479/400:ℚ)⟩,⟨(801/800:ℚ),(23/20:ℚ)⟩,⟨(801/800:ℚ),(23/20:ℚ)⟩]]
  powers := ![⟨![⟨(941236034416,1101840273778),(1349928321576,1542730249070)⟩,⟨(3752668652263,4006060816671),(4703829172314,4946387148430)⟩,⟨(3752668652263,4006060816671),(4703829172314,4946387148430)⟩],![⟨(3319397948086,3885790822022),(3927760493038,4488738273622)⟩,⟨(6329345002974,6756722578293),(7033055629260,7395722655813)⟩,⟨(6329345002974,6756722578293),(7033055629260,7395722655813)⟩],⟨(7462991825298,7487029196726),(12585378505555,12617575347150)⟩⟩,⟨![⟨(4697092415129,4939774963707),(5805109324594,6019443967296)⟩,⟨(941236034416,1101840273778),(1349928321576,1542730249070)⟩,⟨(4697092415129,4939774963707),(5805109324594,6019443967296)⟩],![⟨(7028353266380,7391484014562),(7758507567369,8044965040323)⟩,⟨(3319397948086,3885790822022),(3927760493038,4488738273622)⟩,⟨(7028353266380,7391484014562),(7758507567369,8044965040323)⟩],⟨(10581873619273,10588525524117),(16901174527632,17000014676164)⟩⟩,⟨![⟨(41238848516,59468378229),(160960267875,211968230197)⟩,⟨(17412156184,26594738060),(90295940326,123582509547)⟩,⟨(50407837767191,56581766529484),(61779267564274,70360922259419)⟩],![⟨(771157430276,1112045641067),(1455912875811,1917288531366)⟩,⟨(515700863468,787664045415),(1111676704556,1521483650916)⟩,⟨(20001870029761,22451689862280),(21823912379829,24855435535167)⟩],⟨(160379240886121,165401212374226),(285831721239165,296680791718386)⟩⟩,⟨![⟨(4697092415129,4939774963707),(5805109324594,6019443967296)⟩,⟨(4697092415129,4939774963707),(5805109324594,6019443967296)⟩,⟨(941236034416,1101840273778),(1349928321576,1542730249070)⟩],![⟨(7028353266380,7391484014562),(7758507567369,8044965040323)⟩,⟨(7028353266380,7391484014562),(7758507567369,8044965040323)⟩,⟨(3319397948086,3885790822022),(3927760493038,4488738273622)⟩],⟨(10581873619273,10588525524117),(16901174527632,17000014676164)⟩⟩,⟨![⟨(41238848516,59468378229),(160960267875,211968230197)⟩,⟨(50407837767191,56581766529484),(61779267564274,70360922259419)⟩,⟨(17412156184,26594738060),(90295940326,123582509547)⟩],![⟨(771157430276,1112045641067),(1455912875811,1917288531366)⟩,⟨(20001870029761,22451689862280),(21823912379829,24855435535167)⟩,⟨(515700863468,787664045415),(1111676704556,1521483650916)⟩],⟨(160379240886121,165401212374226),(285831721239165,296680791718386)⟩⟩,⟨![⟨(55887173989948,63196290783983),(68102234371944,78103929939339)⟩,⟨(41238848516,59468378229),(160960267875,211968230197)⟩,⟨(41238848516,59468378229),(160960267875,211968230197)⟩],![⟨(20906273878909,23640468267350),(22754597337680,26096404804485)⟩,⟨(771157430276,1112045641067),(1455912875811,1917288531366)⟩,⟨(771157430276,1112045641067),(1455912875811,1917288531366)⟩],⟨(191515736222881,197902454496089),(342236645626681,355938186122700)⟩⟩,⟨![⟨(11812774359975,11954183054072),(18791624571492,19657722853359)⟩,⟨(10043818402105,10046955625168),(16309567377672,16889504219589)⟩,⟨(10043818402105,10046955625168),(16309567377672,16889504219589)⟩],![⟨(10740090990869,10868658776491),(13104283591157,13708254656045)⟩,⟨(10018755858153,10021885252840),(12332376088977,12770891659425)⟩,⟨(10018755858153,10021885252840),(12332376088977,12770891659425)⟩],⟨(73055138246981,74687321824338),(176899056467572,182637154987526)⟩⟩]
  eps := ![![(2669/50000:ℚ),(2669/50000:ℚ),(3887/100000:ℚ)],![(1283/25000:ℚ),(729/20000:ℚ),(1283/25000:ℚ)],![(2397/10000:ℚ),(2773/50000:ℚ),(5599/100000:ℚ)],![(729/20000:ℚ),(1283/25000:ℚ),(1283/25000:ℚ)],![(2773/50000:ℚ),(2397/10000:ℚ),(5599/100000:ℚ)],![(2699/50000:ℚ),(2699/50000:ℚ),(21997/100000:ℚ)],![(7811/100000:ℚ),(7811/100000:ℚ),(499/6250:ℚ)]]

private def seamIntegratedPath96Step8 : TransverseBlockModel where
  bounds := ![![⟨(-3773/6400:ℚ),(-1701/3200:ℚ)⟩,⟨(611/800:ℚ),(327/400:ℚ)⟩,⟨(611/800:ℚ),(327/400:ℚ)⟩],![⟨(523/640:ℚ),(1393/1600:ℚ)⟩,⟨(-3773/6400:ℚ),(-1701/3200:ℚ)⟩,⟨(523/640:ℚ),(1393/1600:ℚ)⟩],![⟨(1457/6400:ℚ),(217/640:ℚ)⟩,⟨(223/1280:ℚ),(457/1600:ℚ)⟩,⟨(5059/3200:ℚ),(5401/3200:ℚ)⟩],![⟨(523/640:ℚ),(1393/1600:ℚ)⟩,⟨(523/640:ℚ),(1393/1600:ℚ)⟩,⟨(-3773/6400:ℚ),(-1701/3200:ℚ)⟩],![⟨(1457/6400:ℚ),(217/640:ℚ)⟩,⟨(5059/3200:ℚ),(5401/3200:ℚ)⟩,⟨(223/1280:ℚ),(457/1600:ℚ)⟩],![⟨(523/320:ℚ),(1393/800:ℚ)⟩,⟨(1457/6400:ℚ),(217/640:ℚ)⟩,⟨(1457/6400:ℚ),(217/640:ℚ)⟩],![⟨(6687/6400:ℚ),(3871/3200:ℚ)⟩,⟨(1269/1280:ℚ),(37/32:ℚ)⟩,⟨(1269/1280:ℚ),(37/32:ℚ)⟩]]
  powers := ![⟨![⟨(935036915666,1095065693599),(1378480468618,1573163672993)⟩,⟨(3639712558671,3893402302496),(4697092415129,4939774963707)⟩,⟨(3639712558671,3893402302496),(4697092415129,4939774963707)⟩],![⟨(3309177682744,3875533568436),(3966312737280,4526476258506)⟩,⟨(6239713376825,6674624448121),(7028353266380,7391484014562)⟩,⟨(6239713376825,6674624448121),(7028353266380,7391484014562)⟩],⟨(7111106007826,7137797406471),(12617863626236,12650505914653)⟩⟩,⟨![⟨(4690362736059,4933169094950),(5947942365442,6157564478066)⟩,⟨(935036915666,1095065693599),(1378480468618,1573163672993)⟩,⟨(4690362736059,4933169094950),(5947942365442,6157564478066)⟩],![⟨(7023652251462,7387246183371),(7847015023601,8123565764340)⟩,⟨(3309177682744,3875533568436),(3966312737280,4526476258506)⟩,⟨(7023652251462,7387246183371),(7847015023601,8123565764340)⟩],⟨(10547393218485,10553640724292),(17560662670909,17670873648747)⟩⟩,⟨![⟨(38886460663,56296127584),(173200483279,226975593059)⟩,⟨(14259550980,22071514113),(91040747585,124533662554)⟩,⟨(49682272645358,55709611401921),(62464705442489,71197664240089)⟩],![⟨(750307454197,1086223931040),(1506570917869,1974329523166)⟩,⟨(469803300453,727180693776),(1115946515530,1526491274248)⟩,⟨(19877970952386,22289520552351),(21927357556313,24992940091653)⟩],⟨(156417086027394,161270159427074),(291767217551564,302910743526589)⟩⟩,⟨![⟨(4690362736059,4933169094950),(5947942365442,6157564478066)⟩,⟨(4690362736059,4933169094950),(5947942365442,6157564478066)⟩,⟨(935036915666,1095065693599),(1378480468618,1573163672993)⟩],![⟨(7023652251462,7387246183371),(7847015023601,8123565764340)⟩,⟨(7023652251462,7387246183371),(7847015023601,8123565764340)⟩,⟨(3309177682744,3875533568436),(3966312737280,4526476258506)⟩],⟨(10547393218485,10553640724292),(17560662670909,17670873648747)⟩⟩,⟨![⟨(38886460663,56296127584),(173200483279,226975593059)⟩,⟨(49682272645358,55709611401921),(62464705442489,71197664240089)⟩,⟨(14259550980,22071514113),(91040747585,124533662554)⟩],![⟨(750307454197,1086223931040),(1506570917869,1974329523166)⟩,⟨(19877970952386,22289520552351),(21927357556313,24992940091653)⟩,⟨(469803300453,727180693776),(1115946515530,1526491274248)⟩],⟨(156417086027394,161270159427074),(291767217551564,302910743526589)⟩⟩,⟨![⟨(55812437116445,63105747375891),(69664889568526,80025654611793)⟩,⟨(38886460663,56296127584),(173200483279,226975593059)⟩,⟨(38886460663,56296127584),(173200483279,226975593059)⟩],![⟨(20894287482218,23624656000978),(22976913757514,26394107215160)⟩,⟨(750307454197,1086223931040),(1506570917869,1974329523166)⟩,⟨(750307454197,1086223931040),(1506570917869,1974329523166)⟩],⟨(191049975265862,197415820094590),(356947461677209,371411594212954)⟩⟩,⟨![⟨(11659494509653,11788066022027),(19469561732785,20418530057326)⟩,⟨(9681523337626,9702435930100),(16621917028483,17236300084085)⟩,⟨(9681523337626,9702435930100),(16621917028483,17236300084085)⟩],![⟨(10680141922349,10797913923373),(13304844082932,13953337139477)⟩,⟨(9850094380307,9871371094976),(12433048237521,12892601377724)⟩,⟨(9850094380307,9871371094976),(12433048237521,12892601377724)⟩],⟨(69642682521786,71160792212259),(185232850952872,191339117587174)⟩⟩]
  eps := ![![(1469/25000:ℚ),(1469/25000:ℚ),(1097/25000:ℚ)],![(9/160:ℚ),(4087/100000:ℚ),(9/160:ℚ)],![(26511/100000:ℚ),(6171/100000:ℚ),(3119/50000:ℚ)],![(4087/100000:ℚ),(9/160:ℚ),(9/160:ℚ)],![(6171/100000:ℚ),(26511/100000:ℚ),(3119/50000:ℚ)],![(2993/50000:ℚ),(2993/50000:ℚ),(6019/25000:ℚ)],![(8647/100000:ℚ),(8647/100000:ℚ),(8863/100000:ℚ)]]

private def seamIntegratedPath96Step9 : TransverseBlockModel where
  bounds := ![![⟨(-1897/3200:ℚ),(-849/1600:ℚ)⟩,⟨(303/400:ℚ),(523/640:ℚ)⟩,⟨(303/400:ℚ),(523/640:ℚ)⟩],![⟨(1307/1600:ℚ),(701/800:ℚ)⟩,⟨(-1897/3200:ℚ),(-849/1600:ℚ)⟩,⟨(1307/1600:ℚ),(701/800:ℚ)⟩],![⟨(717/3200:ℚ),(553/1600:ℚ)⟩,⟨(527/3200:ℚ),(229/800:ℚ)⟩,⟨(2519/1600:ℚ),(2709/1600:ℚ)⟩],![⟨(1307/1600:ℚ),(701/800:ℚ)⟩,⟨(1307/1600:ℚ),(701/800:ℚ)⟩,⟨(-1897/3200:ℚ),(-849/1600:ℚ)⟩],![⟨(717/3200:ℚ),(553/1600:ℚ)⟩,⟨(2519/1600:ℚ),(2709/1600:ℚ)⟩,⟨(527/3200:ℚ),(229/800:ℚ)⟩],![⟨(1307/800:ℚ),(701/400:ℚ)⟩,⟨(717/3200:ℚ),(553/1600:ℚ)⟩,⟨(717/3200:ℚ),(553/1600:ℚ)⟩],![⟨(3331/3200:ℚ),(391/320:ℚ)⟩,⟨(3141/3200:ℚ),(93/80:ℚ)⟩,⟨(3141/3200:ℚ),(93/80:ℚ)⟩]]
  powers := ![⟨![⟨(928867790388,1088320917945),(1407472999150,1604023526948)⟩,⟨(3529270039903,3783025163648),(4690362736059,4933169094950)⟩,⟨(3529270039903,3783025163648),(4690362736059,4933169094950)⟩],![⟨(3298970927338,3865285356064),(4005026250782,4564319412289)⟩,⟨(6150630182058,6592861551521),(7023652251462,7387246183371)⟩,⟨(6150630182058,6592861551521),(7023652251462,7387246183371)⟩],⟨(6773869525547,6802926256035),(12651213784925,12684314361818)⟩⟩,⟨![⟨(4683640130370,4926569538537),(6093335851470,6297934048311)⟩,⟨(928867790388,1088320917945),(1407472999150,1604023526948)⟩,⟨(4683640130370,4926569538537),(6093335851470,6297934048311)⟩],![⟨(7018952584633,7383009162395),(7935952399245,8202420815015)⟩,⟨(3298970927338,3865285356064),(4005026250782,4564319412289)⟩,⟨(7018952584633,7383009162395),(7935952399245,8202420815015)⟩],⟨(10513036983178,10518882806473),(18241479146073,18363722368506)⟩⟩,⟨![⟨(36634006238,53246629315),(186109827861,242726962016)⟩,⟨(11547218621,18126427952),(91790050237,125490033063)⟩,⟨(48964198168350,54847355566471),(63155558246461,72041680327447)⟩],![⟨(729702880039,1060605234066),(1557969710920,2031925230319)⟩,⟨(425751429245,668329998717),(1120223339610,1531504379382)⟩,⟨(19754328762536,22127855334026),(22030965661395,25130769635343)⟩],⟨(152539159298547,157228050713483),(297810023864055,309254775605994)⟩⟩,⟨![⟨(4683640130370,4926569538537),(6093335851470,6297934048311)⟩,⟨(4683640130370,4926569538537),(6093335851470,6297934048311)⟩,⟨(928867790388,1088320917945),(1407472999150,1604023526948)⟩],![⟨(7018952584633,7383009162395),(7935952399245,8202420815015)⟩,⟨(7018952584633,7383009162395),(7935952399245,8202420815015)⟩,⟨(3298970927338,3865285356064),(4005026250782,4564319412289)⟩],⟨(10513036983178,10518882806473),(18241479146073,18363722368506)⟩⟩,⟨![⟨(36634006238,53246629315),(186109827861,242726962016)⟩,⟨(48964198168350,54847355566471),(63155558246461,72041680327447)⟩,⟨(11547218621,18126427952),(91790050237,125490033063)⟩],![⟨(729702880039,1060605234066),(1557969710920,2031925230319)⟩,⟨(19754328762536,22127855334026),(22030965661395,25130769635343)⟩,⟨(425751429245,668329998717),(1120223339610,1531504379382)⟩],⟨(152539159298547,157228050713483),(297810023864055,309254775605994)⟩⟩,⟨![⟨(55737771658964,63015299135481),(71252989968407,81981828391034)⟩,⟨(36634006238,53246629315),(186109827861,242726962016)⟩,⟨(36634006238,53246629315),(186109827861,242726962016)⟩],![⟨(20882303377163,23608848269022),(23199949521765,26693255696602)⟩,⟨(729702880039,1060605234066),(1557969710920,2031925230319)⟩,⟨(729702880039,1060605234066),(1557969710920,2031925230319)⟩],⟨(190586275039796,196931351871613),(372193341176953,387455279886591)⟩⟩,⟨![⟨(11507640613363,11623648111953),(20164791078358,21200710785049)⟩,⟨(9325934111328,9369423147821),(16938516264089,17588289517980)⟩,⟨(9325934111328,9369423147821),(16938516264089,17588289517980)⟩],![⟨(10620304812062,10727367157587),(13506417451637,14200278545988)⟩,⟨(9679578063023,9724716224905),(12533992841966,13014805516831)⟩,⟨(9679578063023,9724716224905),(12533992841966,13014805516831)⟩],⟨(66354467423222,67764471959138),(193913118478893,200407484681758)⟩⟩]
  eps := ![![(1283/20000:ℚ),(1283/20000:ℚ),(4893/100000:ℚ)],![(3057/50000:ℚ),(4527/100000:ℚ),(3057/50000:ℚ)],![(29077/100000:ℚ),(1699/25000:ℚ),(3439/50000:ℚ)],![(4527/100000:ℚ),(3057/50000:ℚ),(3057/50000:ℚ)],![(1699/25000:ℚ),(29077/100000:ℚ),(3439/50000:ℚ)],![(6571/100000:ℚ),(6571/100000:ℚ),(13067/50000:ℚ)],![(9481/100000:ℚ),(9481/100000:ℚ),(1949/20000:ℚ)]]

private def seamIntegratedPath96Step10 : TransverseBlockModel where
  bounds := ![![⟨(-763/1280:ℚ),(-339/640:ℚ)⟩,⟨(601/800:ℚ),(1307/1600:ℚ)⟩,⟨(601/800:ℚ),(1307/1600:ℚ)⟩],![⟨(2613/3200:ℚ),(1411/1600:ℚ)⟩,⟨(-763/1280:ℚ),(-339/640:ℚ)⟩,⟨(2613/3200:ℚ),(1411/1600:ℚ)⟩],![⟨(1411/6400:ℚ),(1127/3200:ℚ)⟩,⟨(993/6400:ℚ),(459/1600:ℚ)⟩,⟨(5017/3200:ℚ),(1087/640:ℚ)⟩],![⟨(2613/3200:ℚ),(1411/1600:ℚ)⟩,⟨(2613/3200:ℚ),(1411/1600:ℚ)⟩,⟨(-763/1280:ℚ),(-339/640:ℚ)⟩],![⟨(1411/6400:ℚ),(1127/3200:ℚ)⟩,⟨(5017/3200:ℚ),(1087/640:ℚ)⟩,⟨(993/6400:ℚ),(459/1600:ℚ)⟩],![⟨(2613/1600:ℚ),(1411/800:ℚ)⟩,⟨(1411/6400:ℚ),(1127/3200:ℚ)⟩,⟨(1411/6400:ℚ),(1127/3200:ℚ)⟩],![⟨(6637/6400:ℚ),(3949/3200:ℚ)⟩,⟨(6219/6400:ℚ),(187/160:ℚ)⟩,⟨(6219/6400:ℚ),(187/160:ℚ)⟩]]
  powers := ![⟨![⟨(922728566072,1081605868001),(1436910211554,1635313376051)⟩,⟨(3421305210433,3674901453863),(4683640130370,4926569538537)⟩,⟨(3421305210433,3674901453863),(4683640130370,4926569538537)⟩],![⟨(3288777687833,3855046192888),(4043900809921,4602267443509)⟩,⟨(6062096546460,6511435268651),(7018952584633,7383009162395)⟩,⟨(6062096546460,6511435268651),(7018952584633,7383009162395)⟩],⟨(6450767557577,6481918641067),(12685438437783,12719010349745)⟩⟩,⟨![⟨(4676924593327,4919976290847),(6241318802388,6440574509465)⟩,⟨(922728566072,1081605868001),(1436910211554,1635313376051)⟩,⟨(4676924593327,4919976290847),(6241318802388,6440574509465)⟩],![⟨(7014254266024,7378772951790),(8025319002670,8281529374711)⟩,⟨(3288777687833,3855046192888),(4043900809921,4602267443509)⟩,⟨(7014254266024,7378772951790),(8025319002670,8281529374711)⟩],⟨(10478804445169,10484251287436),(18944172770488,19079136210517)⟩⟩,⟨![⟨(34478741004,50316988357),(199711128841,259244040755)⟩,⟨(9233891758,14712702753),(92543865509,126451638207)⟩,⟨(48253567743969,53994927224021),(63851851562024,72893010636243)⟩],![⟨(709344685995,1035191171840),(1610105713153,2090070360817)⟩,⟨(383571411236,611158578040),(1124507172964,1536522960330)⟩,⟨(19630943995050,21966694731793),(22134736439263,25268923911008)⟩],⟨(148743800444428,153273110936494),(303961846909662,315714728068083)⟩⟩,⟨![⟨(4676924593327,4919976290847),(6241318802388,6440574509465)⟩,⟨(4676924593327,4919976290847),(6241318802388,6440574509465)⟩,⟨(922728566072,1081605868001),(1436910211554,1635313376051)⟩],![⟨(7014254266024,7378772951790),(8025319002670,8281529374711)⟩,⟨(7014254266024,7378772951790),(8025319002670,8281529374711)⟩,⟨(3288777687833,3855046192888),(4043900809921,4602267443509)⟩],⟨(10478804445169,10484251287436),(18944172770488,19079136210517)⟩⟩,⟨![⟨(34478741004,50316988357),(199711128841,259244040755)⟩,⟨(48253567743969,53994927224021),(63851851562024,72893010636243)⟩,⟨(9233891758,14712702753),(92543865509,126451638207)⟩],![⟨(709344685995,1035191171840),(1610105713153,2090070360817)⟩,⟨(19630943995050,21966694731793),(22134736439263,25268923911008)⟩,⟨(383571411236,611158578040),(1124507172964,1536522960330)⟩],⟨(148743800444428,153273110936494),(303961846909662,315714728068083)⟩⟩,⟨![⟨(55663177576544,62924945999076),(72866782566060,83972841718160)⟩,⟨(34478741004,50316988357),(199711128841,259244040755)⟩,⟨(34478741004,50316988357),(199711128841,259244040755)⟩],![⟨(20870321564181,23593045071917),(23423702317810,26993847922456)⟩,⟨(709344685995,1035191171840),(1610105713153,2090070360817)⟩,⟨(709344685995,1035191171840),(1610105713153,2090070360817)⟩],⟨(190124598571658,196449011056797),(387990257763764,404086540957568)⟩⟩,⟨![⟨(11357204681991,11460918222879),(20877574589066,22004643293076)⟩,⟨(8980017553809,9044655711281),(17259399587019,17945521748992)⟩,⟨(8980017553809,9044655711281),(17259399587019,17945521748992)⟩],![⟨(10560579869882,10657018664709),(13708998633054,14449074222618)⟩,⟨(9510339484623,9578794898828),(12635209168912,13137503410856)⟩,⟨(9510339484623,9578794898828),(12635209168912,13137503410856)⟩],⟨(63209509674793,64517867446124),(202952078345366,209855375172782)⟩⟩]
  eps := ![![(1739/25000:ℚ),(1739/25000:ℚ),(5403/100000:ℚ)],![(3301/50000:ℚ),(1241/25000:ℚ),(3301/50000:ℚ)],![(15833/50000:ℚ),(7421/100000:ℚ),(7519/100000:ℚ)],![(1241/25000:ℚ),(3301/50000:ℚ),(3301/50000:ℚ)],![(7421/100000:ℚ),(15833/50000:ℚ),(7519/100000:ℚ)],![(447/6250:ℚ),(447/6250:ℚ),(28171/100000:ℚ)],![(10313/100000:ℚ),(10313/100000:ℚ),(10629/100000:ℚ)]]

private def seamIntegratedPath96Step11 : TransverseBlockModel where
  bounds := ![![⟨(-959/1600:ℚ),(-423/800:ℚ)⟩,⟨(149/200:ℚ),(2613/3200:ℚ)⟩,⟨(149/200:ℚ),(2613/3200:ℚ)⟩],![⟨(653/800:ℚ),(71/80:ℚ)⟩,⟨(-959/1600:ℚ),(-423/800:ℚ)⟩,⟨(653/800:ℚ),(71/80:ℚ)⟩],![⟨(347/1600:ℚ),(287/800:ℚ)⟩,⟨(233/1600:ℚ),(23/80:ℚ)⟩,⟨(1249/800:ℚ),(1363/800:ℚ)⟩],![⟨(653/800:ℚ),(71/80:ℚ)⟩,⟨(653/800:ℚ),(71/80:ℚ)⟩,⟨(-959/1600:ℚ),(-423/800:ℚ)⟩],![⟨(347/1600:ℚ),(287/800:ℚ)⟩,⟨(1249/800:ℚ),(1363/800:ℚ)⟩,⟨(233/1600:ℚ),(23/80:ℚ)⟩],![⟨(653/400:ℚ),(71/40:ℚ)⟩,⟨(347/1600:ℚ),(287/800:ℚ)⟩,⟨(347/1600:ℚ),(287/800:ℚ)⟩],![⟨(1653/1600:ℚ),(997/800:ℚ)⟩,⟨(1539/1600:ℚ),(47/40:ℚ)⟩,⟨(1539/1600:ℚ),(47/40:ℚ)⟩]]
  powers := ![⟨![⟨(916619150328,1074920465025),(1466796422092,1667036795298)⟩,⟨(3315782406116,3569003341933),(4676924593327,4919976290847)⟩,⟨(3315782406116,3569003341933),(4676924593327,4919976290847)⟩],![⟨(3278597970205,3844816086915),(4082936192614,4640320063110)⟩,⟨(5974113609507,6430346996859),(7014254266024,7378772951790)⟩,⟨(5974113609507,6430346996859),(7014254266024,7378772951790)⟩],⟨(6141299702691,6174291108566),(12720547156392,12754603659328)⟩⟩,⟨![⟨(4670216120201,4913389348262),(6391920377958,6585507763146)⟩,⟨(916619150328,1074920465025),(1466796422092,1667036795298)⟩,⟨(4670216120201,4913389348262),(6391920377958,6585507763146)⟩],![⟨(7009557295763,7374537551710),(8115114147775,8360890633630)⟩,⟨(3278597970205,3844816086915),(4082936192614,4640320063110)⟩,⟨(7009557295763,7374537551710),(8115114147775,8360890633630)⟩],⟨(10444695137906,10449745685657),(19669302895251,19817701840717)⟩⟩,⟨![⟨(32417953538,47504332767),(214027540852,276548740003)⟩,⟨(7280056818,11784896816),(93302210659,127418495140)⟩,⟨(47550334877018,53152254799572),(64553611015185,73751695375740)⟩],![⟨(689233870070,1009983405554),(1662975465847,2148759771285)⟩,⟨(343291374987,555717287929),(1128798011771,1541547011124)⟩,⟨(19507817188124,21806039272877),(22238669635308,25407402664419)⟩],⟨(145029386033260,149403604443015),(310224416869368,322292466719956)⟩⟩,⟨![⟨(4670216120201,4913389348262),(6391920377958,6585507763146)⟩,⟨(4670216120201,4913389348262),(6391920377958,6585507763146)⟩,⟨(916619150328,1074920465025),(1466796422092,1667036795298)⟩],![⟨(7009557295763,7374537551710),(8115114147775,8360890633630)⟩,⟨(7009557295763,7374537551710),(8115114147775,8360890633630)⟩,⟨(3278597970205,3844816086915),(4082936192614,4640320063110)⟩],⟨(10444695137906,10449745685657),(19669302895251,19817701840717)⟩⟩,⟨![⟨(32417953538,47504332767),(214027540852,276548740003)⟩,⟨(47550334877018,53152254799572),(64553611015185,73751695375740)⟩,⟨(7280056818,11784896816),(93302210659,127418495140)⟩],![⟨(689233870070,1009983405554),(1662975465847,2148759771285)⟩,⟨(19507817188124,21806039272877),(22238669635308,25407402664419)⟩,⟨(343291374987,555717287929),(1128798011771,1541547011124)⟩],⟨(145029386033260,149403604443015),(310224416869368,322292466719956)⟩⟩,⟨![⟨(55588654828232,62834687903015),(74506515150012,85999086918615)⟩,⟨(32417953538,47504332767),(214027540852,276548740003)⟩,⟨(32417953538,47504332767),(214027540852,276548740003)⟩],![⟨(20858342043711,23577246410096),(23648169855190,27295881584961)⟩,⟨(689233870070,1009983405554),(1662975465847,2148759771285)⟩,⟨(689233870070,1009983405554),(1662975465847,2148759771285)⟩],⟨(189664909415252,195968759434419),(404354557441561,421323086724480)⟩⟩,⟨![⟨(11208178741400,11299865285030),(21608175555608,22830708678275)⟩,⟨(8643604549421,8728009898448),(17584601592677,18308046203742)⟩,⟨(8643604549421,8728009898448),(17584601592677,18308046203742)⟩],![⟨(10500967306865,10586868631189),(13912582638174,14699719574065)⟩,⟨(9342381868904,9433610822967),(12736696490847,13260694398365)⟩,⟨(9342381868904,9433610822967),(12736696490847,13260694398365)⟩],⟨(60202365020372,61415207773460),(212362295305737,219696286070220)⟩⟩]
  eps := ![![(7499/100000:ℚ),(7499/100000:ℚ),(1479/25000:ℚ)],![(3543/50000:ℚ),(5399/100000:ℚ),(3543/50000:ℚ)],![(857/2500:ℚ),(4023/50000:ℚ),(4081/50000:ℚ)],![(5399/100000:ℚ),(3543/50000:ℚ),(3543/50000:ℚ)],![(4023/50000:ℚ),(857/2500:ℚ),(4081/50000:ℚ)],![(7729/100000:ℚ),(7729/100000:ℚ),(15093/50000:ℚ)],![(11143/100000:ℚ),(11143/100000:ℚ),(11517/100000:ℚ)]]

private def seamIntegratedPath96Step12 : TransverseBlockModel where
  bounds := ![![⟨(-3857/6400:ℚ),(-1689/3200:ℚ)⟩,⟨(591/800:ℚ),(653/800:ℚ)⟩,⟨(591/800:ℚ),(653/800:ℚ)⟩],![⟨(2611/3200:ℚ),(1429/1600:ℚ)⟩,⟨(-3857/6400:ℚ),(-1689/3200:ℚ)⟩,⟨(2611/3200:ℚ),(1429/1600:ℚ)⟩],![⟨(273/1280:ℚ),(1169/3200:ℚ)⟩,⟨(871/6400:ℚ),(461/1600:ℚ)⟩,⟨(199/128:ℚ),(5469/3200:ℚ)⟩],![⟨(2611/3200:ℚ),(1429/1600:ℚ)⟩,⟨(2611/3200:ℚ),(1429/1600:ℚ)⟩,⟨(-3857/6400:ℚ),(-1689/3200:ℚ)⟩],![⟨(273/1280:ℚ),(1169/3200:ℚ)⟩,⟨(199/128:ℚ),(5469/3200:ℚ)⟩,⟨(871/6400:ℚ),(461/1600:ℚ)⟩],![⟨(2611/1600:ℚ),(1429/800:ℚ)⟩,⟨(273/1280:ℚ),(1169/3200:ℚ)⟩,⟨(273/1280:ℚ),(1169/3200:ℚ)⟩],![⟨(6587/6400:ℚ),(4027/3200:ℚ)⟩,⟨(6093/6400:ℚ),(189/160:ℚ)⟩,⟨(6093/6400:ℚ),(189/160:ℚ)⟩]]
  powers := ![⟨![⟨(910539450891,1068264630343),(1497135964885,1699197369540)⟩,⟨(3212666184644,3465303112179),(4670216120201,4913389348262)⟩,⟨(3212666184644,3465303112179),(4670216120201,4913389348262)⟩],![⟨(3268431780442,3834595046169),(4122132178300,4678476984416)⟩,⟨(5886682522589,6349598151041),(7009557295763,7374537551710)⟩,⟨(5886682522589,6349598151041),(7009557295763,7374537551710)⟩],⟨(5844979685741,5879573586709),(12756549629498,12791104193083)⟩⟩,⟨![⟨(4663514706260,4906808707161),(6545169877774,6732755780933)⟩,⟨(910539450891,1068264630343),(1497135964885,1699197369540)⟩,⟨(4663514706260,4906808707161),(6545169877774,6732755780933)⟩],![⟨(7004861673979,7370302962311),(8205337153907,8440503789683)⟩,⟨(3268431780442,3834595046169),(4122132178300,4678476984416)⟩,⟨(7004861673979,7370302962311),(8205337153907,8440503789683)⟩],⟨(10410708596434,10415365521288),(20417439539243,20580017364413)⟩⟩,⟨![⟨(30448965366,44805813918),(229082544408,294663175596)⟩,⟨(5647980371,9298944029),(94065102971,128390621034)⟩,⟨(46854453169510,52319266942469),(65260862272058,74617774849640)⟩],![⟨(669371450814,984983637525),(1716575589930,2207988460153)⟩,⟨(304941699789,502061907216),(1133095852220,1546576525814)⟩,⟨(19384948883342,21645889487272),(22342764996111,25546205642339)⟩],⟨(141394328794793,145617834495223),(316599487618371,328989883341092)⟩⟩,⟨![⟨(4663514706260,4906808707161),(6545169877774,6732755780933)⟩,⟨(4663514706260,4906808707161),(6545169877774,6732755780933)⟩,⟨(910539450891,1068264630343),(1497135964885,1699197369540)⟩],![⟨(7004861673979,7370302962311),(8205337153907,8440503789683)⟩,⟨(7004861673979,7370302962311),(8205337153907,8440503789683)⟩,⟨(3268431780442,3834595046169),(4122132178300,4678476984416)⟩],⟨(10410708596434,10415365521288),(20417439539243,20580017364413)⟩⟩,⟨![⟨(30448965366,44805813918),(229082544408,294663175596)⟩,⟨(46854453169510,52319266942469),(65260862272058,74617774849640)⟩,⟨(5647980371,9298944029),(94065102971,128390621034)⟩],![⟨(669371450814,984983637525),(1716575589930,2207988460153)⟩,⟨(19384948883342,21645889487272),(22342764996111,25546205642339)⟩,⟨(304941699789,502061907216),(1133095852220,1546576525814)⟩],⟨(141394328794793,145617834495223),(316599487618371,328989883341092)⟩⟩,⟨![⟨(55514203373082,62744524783656),(76172436300316,88060958199170)⟩,⟨(30448965366,44805813918),(229082544408,294663175596)⟩,⟨(30448965366,44805813918),(229082544408,294663175596)⟩],![⟨(20846364816191,23561452283993),(23873349865258,27599354394682)⟩,⟨(669371450814,984983637525),(1716575589930,2207988460153)⟩,⟨(669371450814,984983637525),(1716575589930,2207988460153)⟩],⟨(189207171649922,195490559341949),(421302964766616,439183045005255)⟩⟩,⟨![⟨(11060554832457,11140478259863),(22356858572046,23679290870795)⟩,⟨(8316527262556,8419362612381),(17914156969091,18675912507482)⟩,⟨(8316527262556,8419362612381),(17914156969091,18675912507482)⟩],![⟨(10441467335266,10516917244355),(14117164551356,14952210061410)⟩,⟨(9175708480753,9289167760297),(12838454086076,13384377822333)⟩,⟨(9175708480753,9289167760297),(12838454086076,13384377822333)⟩],⟨(57327758736809,58450905094846),(222156686708696,229944100525038)⟩⟩]
  eps := ![![(8043/100000:ℚ),(8043/100000:ℚ),(3217/50000:ℚ)],![(473/6250:ℚ),(5831/100000:ℚ),(473/6250:ℚ)],![(36917/100000:ℚ),(8671/100000:ℚ),(8807/100000:ℚ)],![(5831/100000:ℚ),(473/6250:ℚ),(473/6250:ℚ)],![(8671/100000:ℚ),(36917/100000:ℚ),(8807/100000:ℚ)],![(4151/50000:ℚ),(4151/50000:ℚ),(32181/100000:ℚ)],![(11971/100000:ℚ),(11971/100000:ℚ),(12407/100000:ℚ)]]

private def seamIntegratedPath96Step13 : TransverseBlockModel where
  bounds := ![![⟨(-1939/3200:ℚ),(-843/1600:ℚ)⟩,⟨(293/400:ℚ),(2611/3200:ℚ)⟩,⟨(293/400:ℚ),(2611/3200:ℚ)⟩],![⟨(261/320:ℚ),(719/800:ℚ)⟩,⟨(-1939/3200:ℚ),(-843/1600:ℚ)⟩,⟨(261/320:ℚ),(719/800:ℚ)⟩],![⟨(671/3200:ℚ),(119/320:ℚ)⟩,⟨(81/640:ℚ),(231/800:ℚ)⟩,⟨(2477/1600:ℚ),(2743/1600:ℚ)⟩],![⟨(261/320:ℚ),(719/800:ℚ)⟩,⟨(261/320:ℚ),(719/800:ℚ)⟩,⟨(-1939/3200:ℚ),(-843/1600:ℚ)⟩],![⟨(671/3200:ℚ),(119/320:ℚ)⟩,⟨(2477/1600:ℚ),(2743/1600:ℚ)⟩,⟨(81/640:ℚ),(231/800:ℚ)⟩],![⟨(261/160:ℚ),(719/400:ℚ)⟩,⟨(671/3200:ℚ),(119/320:ℚ)⟩,⟨(671/3200:ℚ),(119/320:ℚ)⟩],![⟨(3281/3200:ℚ),(2033/1600:ℚ)⟩,⟨(603/640:ℚ),(19/16:ℚ)⟩,⟨(603/640:ℚ),(19/16:ℚ)⟩]]
  powers := ![⟨![⟨(904489375617,1061638285350),(1527933191883,1731798693453)⟩,⟨(3111921326014,3363773164939),(4663514706260,4906808707161)⟩,⟨(3111921326014,3363773164939),(4663514706260,4906808707161)⟩],![⟨(3258279124550,3824383078698),(4161488547924,4716737923093)⟩,⟨(5799804449234,6269190164010),(7004861673979,7370302962311)⟩,⟨(5799804449234,6269190164010),(7004861673979,7370302962311)⟩],⟨(5561335067711,5597309117869),(12793455664742,12828521976964)⟩⟩,⟨![⟨(4656820346776,4900234363927),(6701096741038,6882340604148)⟩,⟨(904489375617,1061638285350),(1527933191883,1731798693453)⟩,⟨(4656820346776,4900234363927),(6701096741038,6882340604148)⟩],![⟨(7000167400801,7366069183747),(8295987345786,8520368048372)⟩,⟨(3258279124550,3824383078698),(4161488547924,4716737923093)⟩,⟨(7000167400801,7366069183747),(8295987345786,8520368048372)⟩],⟨(10376844357412,10381110316168),(21189163524044,21366692475792)⟩⟩,⟨![⟨(28569131096,42218606688),(244899944396,313609666592)⟩,⟨(4301737627,7212198268),(94832559759,129368033079)⟩,⟨(46165876320870,51495892526639),(65973631038804,75491289456006)⟩],![⟨(649758468100,960193612921),(1770902782735,2267751561252)⟩,⟨(268555362373,450253987162),(1137400690512,1551611498473)⟩,⟨(19262339625715,21486245907761),(22447022269437,25685332592515)⟩],⟨(137837076972947,141914142557842),(323088836974014,335808895962072)⟩⟩,⟨![⟨(4656820346776,4900234363927),(6701096741038,6882340604148)⟩,⟨(4656820346776,4900234363927),(6701096741038,6882340604148)⟩,⟨(904489375617,1061638285350),(1527933191883,1731798693453)⟩],![⟨(7000167400801,7366069183747),(8295987345786,8520368048372)⟩,⟨(7000167400801,7366069183747),(8295987345786,8520368048372)⟩,⟨(3258279124550,3824383078698),(4161488547924,4716737923093)⟩],⟨(10376844357412,10381110316168),(21189163524044,21366692475792)⟩⟩,⟨![⟨(28569131096,42218606688),(244899944396,313609666592)⟩,⟨(46165876320870,51495892526639),(65973631038804,75491289456006)⟩,⟨(4301737627,7212198268),(94832559759,129368033079)⟩],![⟨(649758468100,960193612921),(1770902782735,2267751561252)⟩,⟨(19262339625715,21486245907761),(22447022269437,25685332592515)⟩,⟨(268555362373,450253987162),(1137400690512,1551611498473)⟩],⟨(137837076972947,141914142557842),(323088836974014,335808895962072)⟩⟩,⟨![⟨(55439823170155,62654456577376),(77864795386034,90158851644941)⟩,⟨(28569131096,42218606688),(244899944396,313609666592)⟩,⟨(28569131096,42218606688),(244899944396,313609666592)⟩],![⟨(20834389882062,23545662694043),(24099240100829,27904264080252)⟩,⟨(649758468100,960193612921),(1770902782735,2267751561252)⟩,⟨(649758468100,960193612921),(1770902782735,2267751561252)⟩],⟨(188751349879262,195014373668614),(438852589093775,457684969243489)⟩⟩,⟨![⟨(10914325011059,10982746140090),(23123889529410,24550776627115)⟩,⟨(7998619140903,8118591384431),(18248100496669,19049170483837)⟩,⟨(7998619140903,8118591384431),(18248100496669,19049170483837)⟩],![⟨(10382080168544,10447164692424),(14322739528543,15206541200883)⟩,⟨(9010322627091,9145469532006),(12940481238635,13508553030090)⟩,⟨(9010322627091,9145469532006),(12940481238635,13508553030090)⟩],⟨(54580581710891,55619550266676),(232348529729227,240613095967192)⟩⟩]
  eps := ![![(859/10000:ℚ),(859/10000:ℚ),(6957/100000:ℚ)],![(8047/100000:ℚ),(313/5000:ℚ),(8047/100000:ℚ)],![(19789/50000:ℚ),(581/6250:ℚ),(9453/100000:ℚ)],![(313/5000:ℚ),(8047/100000:ℚ),(8047/100000:ℚ)],![(581/6250:ℚ),(19789/50000:ℚ),(9453/100000:ℚ)],![(8871/100000:ℚ),(8871/100000:ℚ),(8539/25000:ℚ)],![(6399/50000:ℚ),(6399/50000:ℚ),(13301/100000:ℚ)]]

private def seamIntegratedPath96Step14 : TransverseBlockModel where
  bounds := ![![⟨(-3899/6400:ℚ),(-1683/3200:ℚ)⟩,⟨(581/800:ℚ),(261/320:ℚ)⟩,⟨(581/800:ℚ),(261/320:ℚ)⟩],![⟨(2609/3200:ℚ),(1447/1600:ℚ)⟩,⟨(-3899/6400:ℚ),(-1683/3200:ℚ)⟩,⟨(2609/3200:ℚ),(1447/1600:ℚ)⟩],![⟨(1319/6400:ℚ),(1211/3200:ℚ)⟩,⟨(749/6400:ℚ),(463/1600:ℚ)⟩,⟨(4933/3200:ℚ),(5503/3200:ℚ)⟩],![⟨(2609/3200:ℚ),(1447/1600:ℚ)⟩,⟨(2609/3200:ℚ),(1447/1600:ℚ)⟩,⟨(-3899/6400:ℚ),(-1683/3200:ℚ)⟩],![⟨(1319/6400:ℚ),(1211/3200:ℚ)⟩,⟨(4933/3200:ℚ),(5503/3200:ℚ)⟩,⟨(749/6400:ℚ),(463/1600:ℚ)⟩],![⟨(2609/1600:ℚ),(1447/800:ℚ)⟩,⟨(1319/6400:ℚ),(1211/3200:ℚ)⟩,⟨(1319/6400:ℚ),(1211/3200:ℚ)⟩],![⟨(6537/6400:ℚ),(821/640:ℚ)⟩,⟨(5967/6400:ℚ),(191/160:ℚ)⟩,⟨(5967/6400:ℚ),(191/160:ℚ)⟩]]
  powers := ![⟨![⟨(898468832485,1055041351512),(1559192472844,1764844371512)⟩,⟨(3013512832995,3264386017056),(4656820346776,4900234363927)⟩,⟨(3013512832995,3264386017056),(4656820346776,4900234363927)⟩],![⟨(3248140008543,3814180192570),(4201005083916,4755102597123)⟩,⟨(5713480565341,6189124486879),(7000167400801,7366069183747)⟩,⟨(5713480565341,6189124486879),(7000167400801,7366069183747)⟩],⟨(5289906959383,5327053594790),(12831275190448,12866867162238)⟩⟩,⟨![⟨(4650133037021,4893666314941),(6859730546341,7034284343627)⟩,⟨(898468832485,1055041351512),(1559192472844,1764844371512)⟩,⟨(4650133037021,4893666314941),(6859730546341,7034284343627)⟩],![⟨(6995474476358,7361836216174),(8387064053423,8600482622667)⟩,⟨(3248140008543,3814180192570),(4201005083916,4755102597123)⟩,⟨(6995474476358,7361836216174),(8387064053423,8600482622667)⟩],⟨(10343101959097,10346979593809),(21985066609636,22178348608385)⟩⟩,⟨![⟨(26775838559,39739909659),(261503868617,333410733433)⟩,⟨(3207243353,5483482390),(95604598363,130350748487)⟩,⟨(45484558128139,50682060650824),(66691943061570,76372279687196)⟩],![⟨(630395983940,935615121591),(1825953814945,2328044337819)⟩,⟨(234168366542,400361922086),(1141712522856,1556651923188)⟩,⟨(19139989963715,21327109069948),(22551441204223,25824783263675)⟩],⟨(134356113693748,138290907602087),(329694266945562,342751449145443)⟩⟩,⟨![⟨(4650133037021,4893666314941),(6859730546341,7034284343627)⟩,⟨(4650133037021,4893666314941),(6859730546341,7034284343627)⟩,⟨(898468832485,1055041351512),(1559192472844,1764844371512)⟩],![⟨(6995474476358,7361836216174),(8387064053423,8600482622667)⟩,⟨(6995474476358,7361836216174),(8387064053423,8600482622667)⟩,⟨(3248140008543,3814180192570),(4201005083916,4755102597123)⟩],⟨(10343101959097,10346979593809),(21985066609636,22178348608385)⟩⟩,⟨![⟨(26775838559,39739909659),(261503868617,333410733433)⟩,⟨(45484558128139,50682060650824),(66691943061570,76372279687196)⟩,⟨(3207243353,5483482390),(95604598363,130350748487)⟩],![⟨(630395983940,935615121591),(1825953814945,2328044337819)⟩,⟨(19139989963715,21327109069948),(22551441204223,25824783263675)⟩,⟨(234168366542,400361922086),(1141712522856,1556651923188)⟩],⟨(134356113693748,138290907602087),(329694266945562,342751449145443)⟩⟩,⟨![⟨(55365514178524,62564483220569),(79583842562748,92293165216419)⟩,⟨(26775838559,39739909659),(261503868617,333410733433)⟩,⟨(26775838559,39739909659),(261503868617,333410733433)⟩],![⟨(20822417241761,23529877640679),(24325838335854,28210608388115)⟩,⟨(630395983940,935615121591),(1825953814945,2328044337819)⟩,⟨(630395983940,935615121591),(1825953814945,2328044337819)⟩],⟨(188297409229979,194540165854129),(457020930882684,476847845686549)⟩⟩,⟨![⟨(10769481348168,10826657949714),(23909535609408,25445555523174)⟩,⟨(7689714918759,7825574377473),(18586467047954,19427870154535)⟩,⟨(7689714918759,7825574377473),(18586467047954,19427870154535)⟩],![⟨(10322806021379,10377611164508),(14529302795547,15462708562672)⟩,⟨(8846227657860,9002520019015),(13042777238223,13633219373266)⟩,⟨(8846227657860,9002520019015),(13042777238223,13633219373266)⟩],⟨(51955886571561,52915908561530),(242951468689141,251717952349208)⟩⟩]
  eps := ![![(4569/50000:ℚ),(4569/50000:ℚ),(7483/100000:ℚ)],![(2131/25000:ℚ),(3343/50000:ℚ),(2131/25000:ℚ)],![(42261/100000:ℚ),(9921/100000:ℚ),(10101/100000:ℚ)],![(3343/50000:ℚ),(2131/25000:ℚ),(2131/25000:ℚ)],![(9921/100000:ℚ),(42261/100000:ℚ),(10101/100000:ℚ)],![(9437/100000:ℚ),(9437/100000:ℚ),(3611/10000:ℚ)],![(13623/100000:ℚ),(13623/100000:ℚ),(14197/100000:ℚ)]]

private def seamIntegratedPath96Step15 : TransverseBlockModel where
  bounds := ![![⟨(-49/80:ℚ),(-21/40:ℚ)⟩,⟨(18/25:ℚ),(2609/3200:ℚ)⟩,⟨(18/25:ℚ),(2609/3200:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-49/80:ℚ),(-21/40:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(81/400:ℚ),(77/200:ℚ)⟩,⟨(43/400:ℚ),(29/100:ℚ)⟩,⟨(307/200:ℚ),(69/40:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-49/80:ℚ),(-21/40:ℚ)⟩],![⟨(81/400:ℚ),(77/200:ℚ)⟩,⟨(307/200:ℚ),(69/40:ℚ)⟩,⟨(43/400:ℚ),(29/100:ℚ)⟩],![⟨(163/100:ℚ),(91/50:ℚ)⟩,⟨(81/400:ℚ),(77/200:ℚ)⟩,⟨(81/400:ℚ),(77/200:ℚ)⟩],![⟨(407/400:ℚ),(259/200:ℚ)⟩,⟨(369/400:ℚ),(6/5:ℚ)⟩,⟨(369/400:ℚ),(6/5:ℚ)⟩]]
  powers := ![⟨![⟨(892477729597,1048473750364),(1590918195310,1798338017964)⟩,⟨(2917405931601,3167114302373),(4650133037021,4893666314941)⟩,⟨(2917405931601,3167114302373),(4650133037021,4893666314941)⟩],![⟨(3238014438451,3803986395876),(4240681570174,4793570726767)⟩,⟨(5627712059416,6109402589453),(6995474476358,7361836216174)⟩,⟨(5627712059416,6109402589453),(6995474476358,7361836216174)⟩],⟨(5030249738602,5068375499933),(12870018257386,12906150027338)⟩⟩,⟨![⟨(4643452772270,4887104556587),(7021101011443,7188609179511)⟩,⟨(892477729597,1048473750364),(1590918195310,1798338017964)⟩,⟨(4643452772270,4887104556587),(7021101011443,7188609179511)⟩],![⟨(6990782900779,7357604059748),(8478566612056,8680846732896)⟩,⟨(3238014438451,3803986395876),(4240681570174,4793570726767)⟩,⟨(6990782900779,7357604059748),(8478566612056,8680846732896)⟩],⟨(10309480941348,10312972879396),(22805751631034,23015619086613)⟩⟩,⟨![⟨(25066508948,37366945314),(278918766344,354089096166)⟩,⟨(2332285653,4073142695),(96381236153,131338784483)⟩,⟨(44810452486182,49877700638825),(67415824126420,77260786129783)⟩],![⟨(611285083348,911250000002),(1881725527710,2388862176855)⟩,⟨(201820283750,352462320683),(1146031345474,1561697794071)⟩,⟨(19017900449312,21168479512282),(22656021550571,25964557405515)⟩],⟨(130949956349845,134746545427587),(336417603985596,349819514268494)⟩⟩,⟨![⟨(4643452772270,4887104556587),(7021101011443,7188609179511)⟩,⟨(4643452772270,4887104556587),(7021101011443,7188609179511)⟩,⟨(892477729597,1048473750364),(1590918195310,1798338017964)⟩],![⟨(6990782900779,7357604059748),(8478566612056,8680846732896)⟩,⟨(6990782900779,7357604059748),(8478566612056,8680846732896)⟩,⟨(3238014438451,3803986395876),(4240681570174,4793570726767)⟩],⟨(10309480941348,10312972879396),(22805751631034,23015619086613)⟩⟩,⟨![⟨(25066508948,37366945314),(278918766344,354089096166)⟩,⟨(44810452486182,49877700638825),(67415824126420,77260786129783)⟩,⟨(2332285653,4073142695),(96381236153,131338784483)⟩],![⟨(611285083348,911250000002),(1881725527710,2388862176855)⟩,⟨(19017900449312,21168479512282),(22656021550571,25964557405515)⟩,⟨(201820283750,352462320683),(1146031345474,1561697794071)⟩],⟨(130949956349845,134746545427587),(336417603985596,349819514268494)⟩⟩,⟨![⟨(55291276357264,62474604649647),(81329828770097,94464298746533)⟩,⟨(25066508948,37366945314),(278918766344,354089096166)⟩,⟨(25066508948,37366945314),(278918766344,354089096166)⟩],![⟨(20810446895729,23514097124336),(24553142365081,28518385082278)⟩,⟨(611285083348,911250000002),(1881725527710,2388862176855)⟩,⟨(611285083348,911250000002),(1881725527710,2388862176855)⟩],⟨(187845315350675,194067899887325),(475825888064548,496691100636054)⟩⟩,⟨![⟨(10626015929834,10672202744054),(24714065278218,26364019947584)⟩,⟨(7389650620372,7540190389200),(18929291587377,19812061739151)⟩,⟨(7389650620372,7540190389200),(18929291587377,19812061739151)⟩],![⟨(10263645109681,10308256850622),(14736849646378,15720707769762)⟩,⟨(8683426967043,8860323163549),(13145341380122,13758376207744)⟩,⟨(8683426967043,8860323163549),(13145341380122,13758376207744)⟩],⟨(49448883876915,50334915445345),(253979522467810,263273760496167)⟩⟩]
  eps := ![![(1211/12500:ℚ),(1211/12500:ℚ),(1603/20000:ℚ)],![(8997/100000:ℚ),(711/10000:ℚ),(8997/100000:ℚ)],![(5621/12500:ℚ),(5273/50000:ℚ),(43/400:ℚ)],![(711/10000:ℚ),(8997/100000:ℚ),(8997/100000:ℚ)],![(5273/50000:ℚ),(5621/12500:ℚ),(43/400:ℚ)],![(1/10:ℚ),(1/10:ℚ),(7609/20000:ℚ)],![(7223/50000:ℚ),(7223/50000:ℚ),(15097/100000:ℚ)]]

private def seamIntegratedPath96 : Fin 16 → TransverseBlockModel := ![seamIntegratedPath96Step0,seamIntegratedPath96Step1,seamIntegratedPath96Step2,seamIntegratedPath96Step3,seamIntegratedPath96Step4,seamIntegratedPath96Step5,seamIntegratedPath96Step6,seamIntegratedPath96Step7,seamIntegratedPath96Step8,seamIntegratedPath96Step9,seamIntegratedPath96Step10,seamIntegratedPath96Step11,seamIntegratedPath96Step12,seamIntegratedPath96Step13,seamIntegratedPath96Step14,seamIntegratedPath96Step15]

private theorem seamIntegratedPath96Step0_valid :
    seamIntegratedPath96Step0.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath96Step1_valid :
    seamIntegratedPath96Step1.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath96Step2_valid :
    seamIntegratedPath96Step2.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath96Step3_valid :
    seamIntegratedPath96Step3.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath96Step4_valid :
    seamIntegratedPath96Step4.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath96Step5_valid :
    seamIntegratedPath96Step5.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath96Step6_valid :
    seamIntegratedPath96Step6.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath96Step7_valid :
    seamIntegratedPath96Step7.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath96Step8_valid :
    seamIntegratedPath96Step8.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath96Step9_valid :
    seamIntegratedPath96Step9.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath96Step10_valid :
    seamIntegratedPath96Step10.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath96Step11_valid :
    seamIntegratedPath96Step11.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath96Step12_valid :
    seamIntegratedPath96Step12.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath96Step13_valid :
    seamIntegratedPath96Step13.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath96Step14_valid :
    seamIntegratedPath96Step14.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath96Step15_valid :
    seamIntegratedPath96Step15.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath96_valid : ∀ i,(seamIntegratedPath96 i).Valid seamIntegratedP seamIntegratedKRange := by
  intro i
  fin_cases i
  · exact seamIntegratedPath96Step0_valid
  · exact seamIntegratedPath96Step1_valid
  · exact seamIntegratedPath96Step2_valid
  · exact seamIntegratedPath96Step3_valid
  · exact seamIntegratedPath96Step4_valid
  · exact seamIntegratedPath96Step5_valid
  · exact seamIntegratedPath96Step6_valid
  · exact seamIntegratedPath96Step7_valid
  · exact seamIntegratedPath96Step8_valid
  · exact seamIntegratedPath96Step9_valid
  · exact seamIntegratedPath96Step10_valid
  · exact seamIntegratedPath96Step11_valid
  · exact seamIntegratedPath96Step12_valid
  · exact seamIntegratedPath96Step13_valid
  · exact seamIntegratedPath96Step14_valid
  · exact seamIntegratedPath96Step15_valid

def seamIntegratedSpatialBox96 : Fin 3 → Fin 3 → RatInterval := ![![⟨(-49/80:ℚ),(-21/40:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-49/80:ℚ),(-21/40:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-49/80:ℚ),(-21/40:ℚ)⟩]]

theorem seamIntegratedPath96_geometry :
    ∀ (i : Fin 16) (k : Fin 7) (j : Fin 3),
      (seamIntegratedPath96 i).bounds k j = transverseCoupledDiagonalPathBlocks seamIntegratedSpatialBox96 seamIntegratedDiagonal seamIntegratedMean (transverseMeshInterval i) k j := by
  decide +kernel

def seamIntegratedCell96KRange : TransverseTaylorCell 16 where
  path := seamIntegratedPath96
  rounded := ![![1736246407895,868891685621,565734367368,263689652628,526593088748,-1032852711,256332075738],![868891685621,1737783371242,301011862030,-303077567451,269228160299,-2065705421,-271293865720],![565734367368,301011862030,1534395268572,-63770162774,708046304428,781066816685,1569869752676],![263689652628,-303077567451,-63770162774,2536860473229,1254264491124,1783532021342,2026116770637],![526593088748,269228160299,708046304428,1254264491124,2488183709442,465461555133,2572425048801],![-1032852711,-2065705421,781066816685,1783532021342,465461555133,2564598838027,2099137282894],![256332075738,-271293865720,1569869752676,2026116770637,2572425048801,2099137282894,4121859437203]]

private theorem seamIntegratedCell96KRange_round0 : ∀ (b : Fin 7), 0≤b →
    |transverseScale*seamIntegratedCell96KRange.matrix seamIntegratedKRange 0 b-(seamIntegratedCell96KRange.rounded 0 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell96KRange_round1 : ∀ (b : Fin 7), 1≤b →
    |transverseScale*seamIntegratedCell96KRange.matrix seamIntegratedKRange 1 b-(seamIntegratedCell96KRange.rounded 1 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell96KRange_round2 : ∀ (b : Fin 7), 2≤b →
    |transverseScale*seamIntegratedCell96KRange.matrix seamIntegratedKRange 2 b-(seamIntegratedCell96KRange.rounded 2 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell96KRange_round3 : ∀ (b : Fin 7), 3≤b →
    |transverseScale*seamIntegratedCell96KRange.matrix seamIntegratedKRange 3 b-(seamIntegratedCell96KRange.rounded 3 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell96KRange_round4 : ∀ (b : Fin 7), 4≤b →
    |transverseScale*seamIntegratedCell96KRange.matrix seamIntegratedKRange 4 b-(seamIntegratedCell96KRange.rounded 4 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell96KRange_round5 : ∀ (b : Fin 7), 5≤b →
    |transverseScale*seamIntegratedCell96KRange.matrix seamIntegratedKRange 5 b-(seamIntegratedCell96KRange.rounded 5 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell96KRange_round6 : ∀ (b : Fin 7), 6≤b →
    |transverseScale*seamIntegratedCell96KRange.matrix seamIntegratedKRange 6 b-(seamIntegratedCell96KRange.rounded 6 b:ℚ)|≤1 := by
  decide +kernel

theorem seamIntegratedCell96KRange_valid : seamIntegratedCell96KRange.Valid seamIntegratedP seamIntegratedKRange := by
  refine TransverseTaylorCell.valid_of_upper_rounding seamIntegratedPath96_valid ?_ ?_ ?_
  · decide +kernel
  · intro a
    fin_cases a
    · exact seamIntegratedCell96KRange_round0
    · exact seamIntegratedCell96KRange_round1
    · exact seamIntegratedCell96KRange_round2
    · exact seamIntegratedCell96KRange_round3
    · exact seamIntegratedCell96KRange_round4
    · exact seamIntegratedCell96KRange_round5
    · exact seamIntegratedCell96KRange_round6
  · decide +kernel


theorem seamIntegratedCell96K0_growth {p : ℝ} (hp : seamIntegratedP.Contains p) {Y : Triple}
    (hY : ∀ i j,(seamIntegratedSpatialBox96 i j).Contains (Y i j))
    (hM : seamIntegratedMean.Contains (averageOffDiagonal Y))
    (hD : seamIntegratedDiagonal.Contains (averageDiagonal Y))
    (hBox : ClosedCyclicBox ((((21/40:ℚ)):ℚ):ℝ) ((((7/10:ℚ)):ℚ):ℝ) ((((18/25:ℚ)):ℚ):ℝ) ((((91/100:ℚ)):ℚ):ℝ) Y) :
    tripleDeficit p ((((3183/2500:ℚ)):ℚ):ℝ) (orbitAverage Y)≤tripleDeficit p ((((3183/2500:ℚ)):ℚ):ℝ) Y := by
  have hp₂ : 2<p := (by norm_num [seamIntegratedP] : (2:ℝ)<seamIntegratedP.lo).trans_le hp.1
  apply TransverseTaylorCell.sound (c:=seamIntegratedCell96KRange) (P:=seamIntegratedP) (K:=seamIntegratedKRange)
    (by norm_num) seamIntegratedCell96KRange_valid hp (by norm_num [seamIntegratedKRange,RatInterval.Contains]) hp₂
    (by norm_num) (by norm_num) (by norm_num) hBox
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro i t ht r j
    change ((seamIntegratedPath96 i).bounds r j).Contains _
    rw [seamIntegratedPath96_geometry]
    have ht' : (transverseMeshInterval i).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(i.val:ℝ)/((16:ℕ):ℝ) := by positivity
    have right : ((i.val+1:ℕ):ℝ)/((16:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact transverseCoupledDiagonalPathBlocks_contains hY hM hD ht' (left.trans ht.1) (ht.2.trans right) r j


theorem seamIntegratedCell96K1_growth {p : ℝ} (hp : seamIntegratedP.Contains p) {Y : Triple}
    (hY : ∀ i j,(seamIntegratedSpatialBox96 i j).Contains (Y i j))
    (hM : seamIntegratedMean.Contains (averageOffDiagonal Y))
    (hD : seamIntegratedDiagonal.Contains (averageDiagonal Y))
    (hBox : ClosedCyclicBox ((((21/40:ℚ)):ℚ):ℝ) ((((7/10:ℚ)):ℚ):ℝ) ((((18/25:ℚ)):ℚ):ℝ) ((((91/100:ℚ)):ℚ):ℝ) Y) :
    tripleDeficit p ((((693/500:ℚ)):ℚ):ℝ) (orbitAverage Y)≤tripleDeficit p ((((693/500:ℚ)):ℚ):ℝ) Y := by
  have hp₂ : 2<p := (by norm_num [seamIntegratedP] : (2:ℝ)<seamIntegratedP.lo).trans_le hp.1
  apply TransverseTaylorCell.sound (c:=seamIntegratedCell96KRange) (P:=seamIntegratedP) (K:=seamIntegratedKRange)
    (by norm_num) seamIntegratedCell96KRange_valid hp (by norm_num [seamIntegratedKRange,RatInterval.Contains]) hp₂
    (by norm_num) (by norm_num) (by norm_num) hBox
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro i t ht r j
    change ((seamIntegratedPath96 i).bounds r j).Contains _
    rw [seamIntegratedPath96_geometry]
    have ht' : (transverseMeshInterval i).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(i.val:ℝ)/((16:ℕ):ℝ) := by positivity
    have right : ((i.val+1:ℕ):ℝ)/((16:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact transverseCoupledDiagonalPathBlocks_contains hY hM hD ht' (left.trans ht.1) (ht.2.trans right) r j


private theorem seed96_matches :
    ∀ a b,seamIntegratedSpatialBox96 a b=(transverseDiagMeanContractBox (transverseMeanContractBox (seedBox 96) seamIntegratedMean) seamIntegratedDiagonal) a b := by
  decide +kernel

theorem seed96_growth : SeedGrowth 96 := by
  intro p hp Y hY hM hD hBox j
  have hLeaf (a b : Fin 3) : (seamIntegratedSpatialBox96 a b).Contains (Y a b) := by
    rw [seed96_matches]
    exact transverseDiagMeanContractBox_contains (transverseMeanContractBox_contains hY hM) hD a b
  fin_cases j
  · exact seamIntegratedCell96K0_growth hp hLeaf hM hD hBox
  · exact seamIntegratedCell96K1_growth hp hLeaf hM hD hBox

end HlawkaSchatten.MiddlePrimal.HlawkaSeamTaylor350To375Slice2
end
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MiddlePrimal
open HlawkaSchatten.MiddlePrimal.HlawkaSeamTaylor350To375Slice2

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

theorem solution (r : Fin 1) (p : ℝ) (Y : Fin 3 → Fin 3 → ℝ) :
    ((7/2:ℚ):ℝ)≤p → p≤((15/4:ℚ):ℝ) →
    (∀ i j, if i=j then -((7/10:ℚ):ℝ)≤Y i j ∧ Y i j≤-((21/40:ℚ):ℝ)
      else ((18/25:ℚ):ℝ)≤Y i j ∧ Y i j≤((91/100:ℚ):ℝ)) →
    (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6=((41/50:ℚ):ℝ) →
    (((-14/25:ℚ):ℝ)≤(Y 0 0+Y 1 1+Y 2 2)/3 ∧ (Y 0 0+Y 1 1+Y 2 2)/3≤((-27/50:ℚ):ℝ)) →
    (∀ (i j : Fin 3),
      let lo : ℚ := if i=j then -(7/10:ℚ) else (18/25:ℚ)
      let hi : ℚ := if i=j then -(21/40:ℚ) else (91/100:ℚ)
      let mid := (lo+hi)/2
      if ((319 >>> (9*r.val)) % 512:ℕ).testBit (8-(i.val*3+j.val))
        then (mid:ℝ)≤Y i j ∧ Y i j≤(hi:ℝ)
        else (lo:ℝ)≤Y i j ∧ Y i j≤(mid:ℝ)) →
    (tripleDeficit p ((3183/2500:ℚ):ℝ) (fun i j => if j=i then (Y 0 0+Y 1 1+Y 2 2)/3 else (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6)≤tripleDeficit p ((3183/2500:ℚ):ℝ) Y) ∧
    (tripleDeficit p ((693/500:ℚ):ℝ) (fun i j => if j=i then (Y 0 0+Y 1 1+Y 2 2)/3 else (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6)≤tripleDeficit p ((693/500:ℚ):ℝ) Y) := by
  intro hlo hhi hBox hM hD hSeed
  have hp : seamIntegratedP.Contains p := ⟨hlo,hhi⟩
  have hmean : seamIntegratedMean.Contains (averageOffDiagonal Y) :=
    ⟨le_of_eq hM.symm,le_of_eq hM⟩
  rw [←seamPublicOrbit Y]
  fin_cases r
  · have hs : ∀ a b,(seedBox 96 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 96) Y).mp hSeed
    exact ⟨seed96_growth hp hs hmean hD hBox 0,seed96_growth hp hs hmean hD hBox 1⟩

#print axioms solution

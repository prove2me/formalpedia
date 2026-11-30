-- Prove2me | solution 1 for Hlawka330.b3s0g1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:20:02.825477+00:00
-- url     : https://prove2.me/submissions/af0f1dc7-a89d-4ce8-8fe0-904dd9d8857d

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

namespace HlawkaSchatten.MiddlePrimal.HlawkaSeam330Band3Slice0

def P : RatInterval := ⟨(69/20:ℚ),(7/2:ℚ)⟩
def K : RatInterval := ⟨(784/625:ℚ),(637/500:ℚ)⟩
def M : RatInterval := ⟨(41/50:ℚ),(41/50:ℚ)⟩
def D : RatInterval := ⟨(-29/50:ℚ),(-21/40:ℚ)⟩
def budget : ℝ := ((11/2000:ℚ):ℝ)

def seedBox (i : Fin 104) : Fin 3 → Fin 3 → RatInterval :=
  seamTransverseGridCell ((21/40:ℚ)) ((7/10:ℚ)) ((18/25:ℚ)) ((91/100:ℚ)) (middleHessianRepresentative i)

abbrev SeedSlack (i : Fin 104) := SeamIntegratedDiagSlackOn ((21/40:ℚ)) ((7/10:ℚ)) ((18/25:ℚ)) ((91/100:ℚ)) P M D K budget (seedBox i)

end HlawkaSchatten.MiddlePrimal.HlawkaSeam330Band3Slice0
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MiddlePrimal
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 30000000

namespace HlawkaSchatten.MiddlePrimal.HlawkaSeam330Band3Slice0

local instance : DecidableEq RatInterval :=
  fun x y => decidable_of_iff (x.lo=y.lo ∧ x.hi=y.hi) (by cases x; cases y; simp)

theorem seed24_slack : SeedSlack 24 := by
  intro p k hp hk Y hY hM hD hBox
  exact ((by decide +kernel : ¬transverseDiagMeanBoxAdmissible (seedBox 24) D)
    (transverseDiagMeanBoxAdmissible_of_contains hY hD)).elim


theorem seed25_slack : SeedSlack 25 := by
  intro p k hp hk Y hY hM hD hBox
  exact ((by decide +kernel : ¬transverseDiagMeanBoxAdmissible (seedBox 25) D)
    (transverseDiagMeanBoxAdmissible_of_contains hY hD)).elim


theorem seed26_slack : SeedSlack 26 := by
  intro p k hp hk Y hY hM hD hBox
  exact ((by decide +kernel : ¬transverseDiagMeanBoxAdmissible (seedBox 26) D)
    (transverseDiagMeanBoxAdmissible_of_contains hY hD)).elim


theorem seed27_slack : SeedSlack 27 := by
  intro p k hp hk Y hY hM hD hBox
  exact ((by decide +kernel : ¬transverseDiagMeanBoxAdmissible (seedBox 27) D)
    (transverseDiagMeanBoxAdmissible_of_contains hY hD)).elim


theorem seed28_slack : SeedSlack 28 := by
  intro p k hp hk Y hY hM hD hBox
  exact ((by decide +kernel : ¬transverseDiagMeanBoxAdmissible (seedBox 28) D)
    (transverseDiagMeanBoxAdmissible_of_contains hY hD)).elim


theorem seed29_slack : SeedSlack 29 := by
  intro p k hp hk Y hY hM hD hBox
  exact ((by decide +kernel : ¬transverseDiagMeanBoxAdmissible (seedBox 29) D)
    (transverseDiagMeanBoxAdmissible_of_contains hY hD)).elim


theorem seed30_slack : SeedSlack 30 := by
  intro p k hp hk Y hY hM hD hBox
  exact ((by decide +kernel : ¬transverseDiagMeanBoxAdmissible (seedBox 30) D)
    (transverseDiagMeanBoxAdmissible_of_contains hY hD)).elim

private def path31_0 : TransverseBlockModel where
  bounds := ![![⟨(-127/200:ℚ),(-133/240:ℚ)⟩,⟨(77/100:ℚ),(41/50:ℚ)⟩,⟨(77/100:ℚ),(41/50:ℚ)⟩],![⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(-473/800:ℚ),(-259/480:ℚ)⟩,⟨(77/100:ℚ),(41/50:ℚ)⟩],![⟨(73/400:ℚ),(169/600:ℚ)⟩,⟨(143/800:ℚ),(667/2400:ℚ)⟩,⟨(311/200:ℚ),(41/25:ℚ)⟩],![⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(77/100:ℚ),(41/50:ℚ)⟩,⟨(-473/800:ℚ),(-259/480:ℚ)⟩],![⟨(73/400:ℚ),(169/600:ℚ)⟩,⟨(311/200:ℚ),(41/25:ℚ)⟩,⟨(143/800:ℚ),(667/2400:ℚ)⟩],![⟨(41/25:ℚ),(173/100:ℚ)⟩,⟨(143/800:ℚ),(667/2400:ℚ)⟩,⟨(143/800:ℚ),(667/2400:ℚ)⟩],![⟨(203/200:ℚ),(86/75:ℚ)⟩,⟨(771/800:ℚ),(2629/2400:ℚ)⟩,⟨(771/800:ℚ),(2629/2400:ℚ)⟩]]
  powers := ![⟨![⟨(1266897261530,1304846357113),(2040365814636,2087225405231)⟩,⟨(4006060816668,4058756543911),(4992849592843,5042637982593)⟩,⟨(4006060816668,4058756543911),(4992849592843,5042637982593)⟩],![⟨(4125348084358,4248920242503),(5060117340535,5176329357630)⟩,⟨(6756722578290,6845600512583),(7425415813271,7499461604094)⟩,⟨(6756722578290,6845600512583),(7425415813271,7499461604094)⟩],⟨(8796081489359,8798807395690),(13996256303189,14007654667111)⟩⟩,⟨![⟨(4939774963704,4989795839843),(6019443967293,6063251330694)⟩,⟨(1153997434890,1190150592453),(1589274949900,1631587917029)⟩,⟨(4006060816668,4058756543911),(4992849592843,5042637982593)⟩],![⟨(7391484014559,7466331251343),(8044965040320,8103513422692)⟩,⟨(3963581476109,4087755049880),(4546285765083,4667326394425)⟩,⟨(6756722578290,6845600512583),(7425415813271,7499461604094)⟩],⟨(10171333886332,10171752280751),(15125435181796,15140597241978)⟩⟩,⟨![⟨(25966896131,28272023774),(118597105528,126353511839)⟩,⟨(24146888494,26317757092),(113162119400,120643893089)⟩,⟨(45863781220783,46887424384368),(55107571875670,56487644872719)⟩],![⟨(779640341759,848850404121),(1494869156914,1592635561131)⟩,⟨(755734199097,823676685328),(1465115585578,1561982481437)⟩,⟨(18967455349213,19390793885245),(20489132910346,21002247498781)⟩],⟨(135525309509885,136383357358339),(194621081741667,196024975053247)⟩⟩,⟨![⟨(4939774963704,4989795839843),(6019443967293,6063251330694)⟩,⟨(4006060816668,4058756543911),(4992849592843,5042637982593)⟩,⟨(1153997434890,1190150592453),(1589274949900,1631587917029)⟩],![⟨(7391484014559,7466331251343),(8044965040320,8103513422692)⟩,⟨(6756722578290,6845600512583),(7425415813271,7499461604094)⟩,⟨(3963581476109,4087755049880),(4546285765083,4667326394425)⟩],⟨(10171333886332,10171752280751),(15125435181796,15140597241978)⟩⟩,⟨![⟨(25966896131,28272023774),(118597105528,126353511839)⟩,⟨(45863781220783,46887424384368),(55107571875670,56487644872719)⟩,⟨(24146888494,26317757092),(113162119400,120643893089)⟩],![⟨(779640341759,848850404121),(1494869156914,1592635561131)⟩,⟨(18967455349213,19390793885245),(20489132910346,21002247498781)⟩,⟨(755734199097,823676685328),(1465115585578,1561982481437)⟩],⟨(135525309509885,136383357358339),(194621081741667,196024975053247)⟩⟩,⟨![⟨(55107571875670,56487644872719),(66261163236361,68102234371947)⟩,⟨(24146888494,26317757092),(113162119400,120643893089)⟩,⟨(24146888494,26317757092),(113162119400,120643893089)⟩],![⟨(20489132910346,21002247498781),(22139451113087,22754597337683)⟩,⟨(755734199097,823676685328),(1465115585578,1561982481437)⟩,⟨(755734199097,823676685328),(1465115585578,1561982481437)⟩],⟨(185451048360091,186766966885885),(267579877696336,269717890692472)⟩⟩,⟨![⟨(10527078119348,10534917716347),(16034606188814,16144706620474)⟩,⟨(8787702962759,8803941521113),(13694580655080,13757125696822)⟩,⟨(8787702962759,8803941521113),(13694580655080,13757125696822)⟩],![⟨(10218232055471,10225841652404),(12195059466209,12278795935663)⟩,⟨(9461207918306,9478691028231),(11412743308465,11464866883812)⟩,⟨(9461207918306,9478691028231),(11412743308465,11464866883812)⟩],⟨(58535386384441,58786370244450),(124342106578836,125103260358916)⟩⟩]
  eps := ![![(6773/100000:ℚ),(6773/100000:ℚ),(203/5000:ℚ)],![(2501/50000:ℚ),(769/20000:ℚ),(1061/20000:ℚ)],![(26379/100000:ℚ),(671/12500:ℚ),(1343/25000:ℚ)],![(769/20000:ℚ),(2501/50000:ℚ),(1061/20000:ℚ)],![(671/12500:ℚ),(26379/100000:ℚ),(1343/25000:ℚ)],![(164/3125:ℚ),(164/3125:ℚ),(6649/25000:ℚ)],![(7203/100000:ℚ),(7203/100000:ℚ),(7383/100000:ℚ)]]

private def path31_1 : TransverseBlockModel where
  bounds := ![![⟨(-69/100:ℚ),(-7/12:ℚ)⟩,⟨(18/25:ℚ),(327/400:ℚ)⟩,⟨(18/25:ℚ),(327/400:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-241/400:ℚ),(-21/40:ℚ)⟩,⟨(18/25:ℚ),(327/400:ℚ)⟩],![⟨(1/8:ℚ),(119/400:ℚ)⟩,⟨(47/400:ℚ),(29/100:ℚ)⟩,⟨(147/100:ℚ),(327/200:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(18/25:ℚ),(327/400:ℚ)⟩,⟨(-241/400:ℚ),(-21/40:ℚ)⟩],![⟨(1/8:ℚ),(119/400:ℚ)⟩,⟨(147/100:ℚ),(327/200:ℚ)⟩,⟨(47/400:ℚ),(29/100:ℚ)⟩],![⟨(33/20:ℚ),(91/50:ℚ)⟩,⟨(47/400:ℚ),(29/100:ℚ)⟩,⟨(47/400:ℚ),(29/100:ℚ)⟩],![⟨(97/100:ℚ),(483/400:ℚ)⟩,⟨(347/400:ℚ),(221/200:ℚ)⟩,⟨(347/400:ℚ),(221/200:ℚ)⟩]]
  powers := ![⟨![⟨(1516033433033,1557445790268),(2728800698582,2779901213048)⟩,⟨(3167114302370,3219564371149),(4939774963704,4989795839843)⟩,⟨(3167114302370,3219564371149),(4939774963704,4989795839843)⟩],![⟨(4455281925650,4576983546907),(5731570465412,5838901938767)⟩,⟨(6109402589450,6210579419653),(7391484014559,7466331251343)⟩,⟨(6109402589450,6210579419653),(7391484014559,7466331251343)⟩],⟨(6603913954937,6610535903471),(15170171015768,15185486508477)⟩⟩,⟨![⟨(4887104556584,4937348129574),(7188609179508,7222587359990)⟩,⟨(1048473750361,1082803365012),(1697655947800,1741212702656)⟩,⟨(3167114302370,3219564371149),(4939774963704,4989795839843)⟩],![⟨(7357604059745,7433246459519),(8680846732893,8721878227255)⟩,⟨(3803986395873,3928538285754),(4676657627247,4796646621525)⟩,⟨(6109402589450,6210579419653),(7391484014559,7466331251343)⟩],⟨(8511488246589,8514802374612),(17678046469141,17702450375610)⟩⟩,⟨![⟨(6905339659,7661954083),(143616518736,152591396174)⟩,⟨(5560739276,6189144749),(131338784480,139724670057)⟩,⟨(37778508235088,38513294591879),(54530095921672,55887173989951)⟩],![⟨(441941738240,490365061187),(1622670927051,1724074810222)⟩,⟨(402769707772,448285721868),(1561697794068,1661411058930)⟩,⟨(17482765623160,17822802809885),(20398618119189,20906273878912)⟩],⟨(97144297371039,97680562619567),(191375641773053,192748275830896)⟩⟩,⟨![⟨(4887104556584,4937348129574),(7188609179508,7222587359990)⟩,⟨(3167114302370,3219564371149),(4939774963704,4989795839843)⟩,⟨(1048473750361,1082803365012),(1697655947800,1741212702656)⟩],![⟨(7357604059745,7433246459519),(8680846732893,8721878227255)⟩,⟨(6109402589450,6210579419653),(7391484014559,7466331251343)⟩,⟨(3803986395873,3928538285754),(4676657627247,4796646621525)⟩],⟨(8511488246589,8514802374612),(17678046469141,17702450375610)⟩⟩,⟨![⟨(6905339659,7661954083),(143616518736,152591396174)⟩,⟨(37778508235088,38513294591879),(54530095921672,55887173989951)⟩,⟨(5560739276,6189144749),(131338784480,139724670057)⟩],![⟨(441941738240,490365061187),(1622670927051,1724074810222)⟩,⟨(17482765623160,17822802809885),(20398618119189,20906273878912)⟩,⟨(402769707772,448285721868),(1561697794068,1661411058930)⟩],⟨(97144297371039,97680562619567),(191375641773053,192748275830896)⟩⟩,⟨![⟨(56275531773086,57702390397438),(78930760733354,81329828770100)⟩,⟨(5560739276,6189144749),(131338784480,139724670057)⟩,⟨(5560739276,6189144749),(131338784480,139724670057)⟩],![⟨(20670535086532,21194633754799),(23828873545873,24553142365084)⟩,⟨(402769707772,448285721868),(1561697794068,1661411058930)⟩,⟨(402769707772,448285721868),(1561697794068,1661411058930)⟩],⟨(192000356056252,193378996816561),(362415482954055,365579691589558)⟩⟩,⟨![⟨(8988786596537,9002486591966),(19165079759919,19346614944435)⟩,⟨(6080554593959,6123922951336),(14112366907950,14182995760357)⟩,⟨(6080554593959,6123922951336),(14112366907950,14182995760357)⟩],![⟨(9553392067741,9567952590037),(13144266388843,13268771314162)⟩,⟨(8079867244422,8137495305282),(11557803409389,11615647313001)⟩,⟨(8079867244422,8137495305282),(11557803409389,11615647313001)⟩],⟨(36001800617638,36113639165412),(144730820939216,145670328846203)⟩⟩]
  eps := ![![(2069/20000:ℚ),(2069/20000:ℚ),(8187/100000:ℚ)],![(4251/50000:ℚ),(7609/100000:ℚ),(4631/50000:ℚ)],![(6363/12500:ℚ),(1271/12500:ℚ),(1273/12500:ℚ)],![(7609/100000:ℚ),(4251/50000:ℚ),(4631/50000:ℚ)],![(1271/12500:ℚ),(6363/12500:ℚ),(1273/12500:ℚ)],![(9291/100000:ℚ),(9291/100000:ℚ),(10369/20000:ℚ)],![(13211/100000:ℚ),(13211/100000:ℚ),(13903/100000:ℚ)]]

private def path31 : Fin 2 → TransverseBlockModel := ![path31_0,path31_1]

private def cell31 : TransverseTaylorCell 2 where
  path := path31
  rounded := ![![26083137612,13108703596,9354461764,6361467345,7853933875,545282300,2827862163],![13108703596,26217407192,3538276719,-2447712119,5571354012,1090564601,-4480789412],![9354461764,3538276719,21667480755,1252053937,11301141732,12205072053,23242530818],![6361467345,-2447712119,1252053937,34424844325,18211984832,24962435623,29089051289],![7853933875,5571354012,11301141732,18211984832,35084767468,7174526067,36892746748],![545282300,1090564601,12205072053,24962435623,7174526067,37167507676,29992981609],![2827862163,-4480789412,23242530818,29089051289,36892746748,29992981609,57903223011]]

private theorem cell31_valid : (cell31).ShiftValid P K 2282194667 := by
  refine TransverseTaylorCell.shiftValid_of_upper_rounding ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

private def spatial31 : Fin 3 → Fin 3 → RatInterval := ![![⟨(-69/100:ℚ),(-49/80:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-241/400:ℚ),(-21/40:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(-241/400:ℚ),(-21/40:ℚ)⟩]]

private theorem spatial31_matches : ∀ a b, spatial31 a b =
    transverseDiagMeanContractBox (transverseMeanContractBox (seedBox 31) M) D a b := by
  decide +kernel

private theorem cell31_path_matches : ∀ (j : Fin 2) (r : Fin 7) (l : Fin 3),
    ((cell31).path j).bounds r l =
      transverseCoupledDiagonalPathBlocks spatial31 D M (transverseMeshInterval j) r l := by
  decide +kernel

theorem seed31_slack : SeedSlack 31 := by
  intro p k hp hk Y hY hM hD hBox
  have hp₂ : 2<p := (by norm_num [P] : (2:ℝ)<P.lo).trans_le hp.1
  have hLeaf (a b : Fin 3) : (spatial31 a b).Contains (Y a b) := by
    rw [spatial31_matches]
    exact transverseDiagMeanContractBox_contains (transverseMeanContractBox_contains hY hM) hD a b
  apply TransverseTaylorCell.sound_shifted (c:=cell31) (P:=P) (K:=K)
    (by norm_num) cell31_valid hp hk hp₂ (by norm_num) (by norm_num) (by norm_num) hBox
  · exact (seamTransverseSquares_le_box hBox).trans (by norm_num : _≤((12339/160000:ℚ):ℝ))
  · norm_num [P,budget,transverseScale]
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro j t ht r l
    rw [cell31_path_matches]
    have ht' : (transverseMeshInterval j).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(j.val:ℝ)/((2:ℕ):ℝ) := by positivity
    have right : ((j.val+1:ℕ):ℝ)/((2:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt j.isLt)
    exact transverseCoupledDiagonalPathBlocks_contains hLeaf hM hD ht'
      (left.trans ht.1) (ht.2.trans right) r l

private def path32_0 : TransverseBlockModel where
  bounds := ![![⟨(-127/200:ℚ),(-133/240:ℚ)⟩,⟨(77/100:ℚ),(41/50:ℚ)⟩,⟨(77/100:ℚ),(41/50:ℚ)⟩],![⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(-473/800:ℚ),(-259/480:ℚ)⟩,⟨(77/100:ℚ),(41/50:ℚ)⟩],![⟨(73/400:ℚ),(169/600:ℚ)⟩,⟨(143/800:ℚ),(667/2400:ℚ)⟩,⟨(77/50:ℚ),(41/25:ℚ)⟩],![⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(-473/800:ℚ),(-259/480:ℚ)⟩],![⟨(73/400:ℚ),(169/600:ℚ)⟩,⟨(127/80:ℚ),(673/400:ℚ)⟩,⟨(143/800:ℚ),(667/2400:ℚ)⟩],![⟨(327/200:ℚ),(173/100:ℚ)⟩,⟨(181/800:ℚ),(781/2400:ℚ)⟩,⟨(143/800:ℚ),(667/2400:ℚ)⟩],![⟨(1:ℚ),(86/75:ℚ)⟩,⟨(797/800:ℚ),(2743/2400:ℚ)⟩,⟨(759/800:ℚ),(2629/2400:ℚ)⟩]]
  powers := ![⟨![⟨(1266897261530,1304846357113),(2040365814636,2087225405231)⟩,⟨(4006060816668,4058756543911),(4992849592843,5042637982593)⟩,⟨(4006060816668,4058756543911),(4992849592843,5042637982593)⟩],![⟨(4125348084358,4248920242503),(5060117340535,5176329357630)⟩,⟨(6756722578290,6845600512583),(7425415813271,7499461604094)⟩,⟨(6756722578290,6845600512583),(7425415813271,7499461604094)⟩],⟨(8796081489359,8798807395690),(13996256303189,14007654667111)⟩⟩,⟨![⟨(4939774963704,4989795839843),(6019443967293,6063251330694)⟩,⟨(1153997434890,1190150592453),(1589274949900,1631587917029)⟩,⟨(4006060816668,4058756543911),(4992849592843,5042637982593)⟩],![⟨(7391484014559,7466331251343),(8044965040320,8103513422692)⟩,⟨(3963581476109,4087755049880),(4546285765083,4667326394425)⟩,⟨(6756722578290,6845600512583),(7425415813271,7499461604094)⟩],⟨(10171333886332,10171752280751),(15125435181796,15140597241978)⟩⟩,⟨![⟨(25966896131,28272023774),(118597105528,126353511839)⟩,⟨(24146888494,26317757092),(113162119400,120643893089)⟩,⟨(44355398650762,45323404309003),(55107571875670,56487644872719)⟩],![⟨(779640341759,848850404121),(1494869156914,1592635561131)⟩,⟨(755734199097,823676685328),(1465115585578,1561982481437)⟩,⟨(18702731763687,19110897414827),(20489132910346,21002247498781)⟩],⟨(128000276189605,128792865184000),(194621081741667,196024975053247)⟩⟩,⟨![⟨(4939774963704,4989795839843),(6019443967293,6063251330694)⟩,⟨(4939774963704,4989795839843),(6019443967293,6063251330694)⟩,⟨(1153997434890,1190150592453),(1589274949900,1631587917029)⟩],![⟨(7391484014559,7466331251343),(8044965040320,8103513422692)⟩,⟨(7391484014559,7466331251343),(8044965040320,8103513422692)⟩,⟨(3963581476109,4087755049880),(4546285765083,4667326394425)⟩],⟨(11831753697523,11836573377345),(17256572562451,17279385022343)⟩⟩,⟨![⟨(25966896131,28272023774),(118597105528,126353511839)⟩,⟨(49256367650242,50407837767194),(60192863137027,61779267564277)⟩,⟨(24146888494,26317757092),(113162119400,120643893089)⟩],![⟨(779640341759,848850404121),(1494869156914,1592635561131)⟩,⟨(19544965773547,20001870029764),(21263505101073,21823912379832)⟩,⟨(755734199097,823676685328),(1465115585578,1561982481437)⟩],⟨(153096859212518,154111642449102),(226683126237033,228402619340867)⟩⟩,⟨![⟨(54530095921672,55887173989951),(66261163236361,68102234371947)⟩,⟨(55088387157,59337689022),(196579973677,207930061958)⟩,⟨(24146888494,26317757092),(113162119400,120643893089)⟩],![⟨(20398618119189,20906273878912),(22139451113087,22754597337683)⟩,⟨(1076174957458,1159186867715),(1856349255747,1963530712402)⟩,⟨(755734199097,823676685328),(1465115585578,1561982481437)⟩],⟨(182319523453316,183605650196246),(268164575309115,270308688754406)⟩⟩,⟨![⟨(9999999999999,10000000000002),(16034606188814,16144706620474)⟩,⟨(9869364081350,9871218239664),(15854416108821,15960664940616)⟩,⟨(8318236448500,8340146353140),(13694580655080,13757125696822)⟩],![⟨(9999999999999,10000000000002),(12195059466209,12278795935663)⟩,⟨(9943802767379,9945670910495),(12137273001121,12218611290005)⟩,⟨(9241185401081,9265526316628),(11412743308465,11464866883812)⟩],⟨(58838906197870,59091931449290),(135265962887061,136121737413823)⟩⟩]
  eps := ![![(6773/100000:ℚ),(6773/100000:ℚ),(203/5000:ℚ)],![(2501/50000:ℚ),(769/20000:ℚ),(1061/20000:ℚ)],![(26379/100000:ℚ),(1169/20000:ℚ),(5849/100000:ℚ)],![(729/20000:ℚ),(2501/50000:ℚ),(2501/50000:ℚ)],![(693/12500:ℚ),(26379/100000:ℚ),(1387/25000:ℚ)],![(5349/100000:ℚ),(2699/50000:ℚ),(24037/100000:ℚ)],![(7903/100000:ℚ),(8081/100000:ℚ),(253/3125:ℚ)]]

private def path32_1 : TransverseBlockModel where
  bounds := ![![⟨(-69/100:ℚ),(-7/12:ℚ)⟩,⟨(18/25:ℚ),(327/400:ℚ)⟩,⟨(18/25:ℚ),(327/400:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-241/400:ℚ),(-21/40:ℚ)⟩,⟨(18/25:ℚ),(327/400:ℚ)⟩],![⟨(1/8:ℚ),(119/400:ℚ)⟩,⟨(47/400:ℚ),(29/100:ℚ)⟩,⟨(36/25:ℚ),(327/200:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-241/400:ℚ),(-21/40:ℚ)⟩],![⟨(1/8:ℚ),(119/400:ℚ)⟩,⟨(307/200:ℚ),(69/40:ℚ)⟩,⟨(47/400:ℚ),(29/100:ℚ)⟩],![⟨(163/100:ℚ),(91/50:ℚ)⟩,⟨(17/80:ℚ),(77/200:ℚ)⟩,⟨(47/400:ℚ),(29/100:ℚ)⟩],![⟨(47/50:ℚ),(483/400:ℚ)⟩,⟨(373/400:ℚ),(6/5:ℚ)⟩,⟨(67/80:ℚ),(221/200:ℚ)⟩]]
  powers := ![⟨![⟨(1516033433033,1557445790268),(2728800698582,2779901213048)⟩,⟨(3167114302370,3219564371149),(4939774963704,4989795839843)⟩,⟨(3167114302370,3219564371149),(4939774963704,4989795839843)⟩],![⟨(4455281925650,4576983546907),(5731570465412,5838901938767)⟩,⟨(6109402589450,6210579419653),(7391484014559,7466331251343)⟩,⟨(6109402589450,6210579419653),(7391484014559,7466331251343)⟩],⟨(6603913954937,6610535903471),(15170171015768,15185486508477)⟩⟩,⟨![⟨(4887104556584,4937348129574),(7188609179508,7222587359990)⟩,⟨(1048473750361,1082803365012),(1697655947800,1741212702656)⟩,⟨(3167114302370,3219564371149),(4939774963704,4989795839843)⟩],![⟨(7357604059745,7433246459519),(8680846732893,8721878227255)⟩,⟨(3803986395873,3928538285754),(4676657627247,4796646621525)⟩,⟨(6109402589450,6210579419653),(7391484014559,7466331251343)⟩],⟨(8511488246589,8514802374612),(17678046469141,17702450375610)⟩⟩,⟨![⟨(6905339659,7661954083),(143616518736,152591396174)⟩,⟨(5560739276,6189144749),(131338784480,139724670057)⟩,⟨(35184436321596,35831808000002),(54530095921672,55887173989951)⟩],![⟨(441941738240,490365061187),(1622670927051,1724074810222)⟩,⟨(402769707772,448285721868),(1561697794068,1661411058930)⟩,⟨(16967803010028,17280000000002),(20398618119189,20906273878912)⟩],⟨(86020468308978,86469861020419),(191375641773053,192748275830896)⟩⟩,⟨![⟨(4887104556584,4937348129574),(7188609179508,7222587359990)⟩,⟨(4887104556584,4937348129574),(7188609179508,7222587359990)⟩,⟨(1048473750361,1082803365012),(1697655947800,1741212702656)⟩],![⟨(7357604059745,7433246459519),(8680846732893,8721878227255)⟩,⟨(7357604059745,7433246459519),(8680846732893,8721878227255)⟩,⟨(3803986395873,3928538285754),(4676657627247,4796646621525)⟩],⟨(11447686055338,11451434262202),(22786451252242,22831936029019)⟩⟩,⟨![⟨(6905339659,7661954083),(143616518736,152591396174)⟩,⟨(43860533542135,44810452486185),(65602802571335,67415824126423)⟩,⟨(5560739276,6189144749),(131338784480,139724670057)⟩],![⟨(441941738240,490365061187),(1622670927051,1724074810222)⟩,⟨(18614747548359,19017900449315),(22046730542771,22656021550574)⟩,⟨(402769707772,448285721868),(1561697794068,1661411058930)⟩],⟨(125386420259155,126156521514336),(263339675260791,265433542014580)⟩⟩,⟨![⟨(53956930452858,55291276357267),(78930760733354,81329828770100)⟩,⟨(44234005778,47795644657),(354089096163,371397962455)⟩,⟨(5560739276,6189144749),(131338784480,139724670057)⟩],![⟨(20308227804154,20810446895732),(23828873545873,24553142365084)⟩,⟨(979576598586,1058450262261),(2388862176852,2505636447658)⟩,⟨(402769707772,448285721868),(1561697794068,1661411058930)⟩],⟨(178892430564525,180146104396493),(364176702576491,367360600369100)⟩⟩,⟨![⟨(8052810653383,8077762777064),(19165079759919,19346614944435)⟩,⟨(7830165503414,7857574360222),(18757514846480,18929291587380)⟩,⟨(5375846443649,5423724411555),(14112366907950,14182995760357)⟩],![⟨(9113638131941,9141877294097),(13144266388843,13268771314162)⟩,⟨(9004783190753,9036303701137),(13026051976722,13145341380125)⟩,⟨(7664383434920,7732643402529),(11557803409389,11615647313001)⟩],⟨(36319471049573,36433071400872),(170213950502540,171386168249145)⟩⟩]
  eps := ![![(2069/20000:ℚ),(2069/20000:ℚ),(8187/100000:ℚ)],![(4251/50000:ℚ),(7609/100000:ℚ),(4631/50000:ℚ)],![(6363/12500:ℚ),(11203/100000:ℚ),(561/5000:ℚ)],![(711/10000:ℚ),(4251/50000:ℚ),(4251/50000:ℚ)],![(2089/20000:ℚ),(6363/12500:ℚ),(523/5000:ℚ)],![(973/10000:ℚ),(1981/20000:ℚ),(41673/100000:ℚ)],![(7217/50000:ℚ),(7549/50000:ℚ),(7577/50000:ℚ)]]

private def path32 : Fin 2 → TransverseBlockModel := ![path32_0,path32_1]

private def cell32 : TransverseTaylorCell 2 where
  path := path32
  rounded := ![![23725483792,11770557466,9461893070,7265679606,6751188214,1735610964,2956622277],![11770557466,23114221166,4536310261,-142385258,7375026308,3684025069,-1948323855],![9461893070,4536310261,19461092953,-595964845,9107918319,10353947235,21331348726],![7265679606,-142385258,-595964845,31627216248,15908229695,21951901194,27064086622],![6751188214,7375026308,9107918319,15908229695,31073342166,4841663136,33531040520],![1735610964,3684025069,10353947235,21951901194,4841663136,34001198547,27939997979],![2956622277,-1948323855,21331348726,27064086622,33531040520,27939997979,55702701130]]

private theorem cell32_valid : (cell32).ShiftValid P K 2282194667 := by
  refine TransverseTaylorCell.shiftValid_of_upper_rounding ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

private def spatial32 : Fin 3 → Fin 3 → RatInterval := ![![⟨(-69/100:ℚ),(-49/80:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-241/400:ℚ),(-21/40:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-241/400:ℚ),(-21/40:ℚ)⟩]]

private theorem spatial32_matches : ∀ a b, spatial32 a b =
    transverseDiagMeanContractBox (transverseMeanContractBox (seedBox 32) M) D a b := by
  decide +kernel

private theorem cell32_path_matches : ∀ (j : Fin 2) (r : Fin 7) (l : Fin 3),
    ((cell32).path j).bounds r l =
      transverseCoupledDiagonalPathBlocks spatial32 D M (transverseMeshInterval j) r l := by
  decide +kernel

theorem seed32_slack : SeedSlack 32 := by
  intro p k hp hk Y hY hM hD hBox
  have hp₂ : 2<p := (by norm_num [P] : (2:ℝ)<P.lo).trans_le hp.1
  have hLeaf (a b : Fin 3) : (spatial32 a b).Contains (Y a b) := by
    rw [spatial32_matches]
    exact transverseDiagMeanContractBox_contains (transverseMeanContractBox_contains hY hM) hD a b
  apply TransverseTaylorCell.sound_shifted (c:=cell32) (P:=P) (K:=K)
    (by norm_num) cell32_valid hp hk hp₂ (by norm_num) (by norm_num) (by norm_num) hBox
  · exact (seamTransverseSquares_le_box hBox).trans (by norm_num : _≤((12339/160000:ℚ):ℝ))
  · norm_num [P,budget,transverseScale]
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro j t ht r l
    rw [cell32_path_matches]
    have ht' : (transverseMeshInterval j).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(j.val:ℝ)/((2:ℕ):ℝ) := by positivity
    have right : ((j.val+1:ℕ):ℝ)/((2:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt j.isLt)
    exact transverseCoupledDiagonalPathBlocks_contains hLeaf hM hD ht'
      (left.trans ht.1) (ht.2.trans right) r l

private def path33_0 : TransverseBlockModel where
  bounds := ![![⟨(-127/200:ℚ),(-133/240:ℚ)⟩,⟨(77/100:ℚ),(41/50:ℚ)⟩,⟨(77/100:ℚ),(41/50:ℚ)⟩],![⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(-473/800:ℚ),(-259/480:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩],![⟨(73/400:ℚ),(169/600:ℚ)⟩,⟨(143/800:ℚ),(667/2400:ℚ)⟩,⟨(127/80:ℚ),(673/400:ℚ)⟩],![⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(-473/800:ℚ),(-259/480:ℚ)⟩],![⟨(73/400:ℚ),(169/600:ℚ)⟩,⟨(127/80:ℚ),(673/400:ℚ)⟩,⟨(143/800:ℚ),(667/2400:ℚ)⟩],![⟨(327/200:ℚ),(173/100:ℚ)⟩,⟨(181/800:ℚ),(781/2400:ℚ)⟩,⟨(181/800:ℚ),(781/2400:ℚ)⟩],![⟨(1:ℚ),(86/75:ℚ)⟩,⟨(797/800:ℚ),(2743/2400:ℚ)⟩,⟨(797/800:ℚ),(2743/2400:ℚ)⟩]]
  powers := ![⟨![⟨(1266897261530,1304846357113),(2040365814636,2087225405231)⟩,⟨(4006060816668,4058756543911),(4992849592843,5042637982593)⟩,⟨(4006060816668,4058756543911),(4992849592843,5042637982593)⟩],![⟨(4125348084358,4248920242503),(5060117340535,5176329357630)⟩,⟨(6756722578290,6845600512583),(7425415813271,7499461604094)⟩,⟨(6756722578290,6845600512583),(7425415813271,7499461604094)⟩],⟨(8796081489359,8798807395690),(13996256303189,14007654667111)⟩⟩,⟨![⟨(4939774963704,4989795839843),(6019443967293,6063251330694)⟩,⟨(1153997434890,1190150592453),(1589274949900,1631587917029)⟩,⟨(4939774963704,4989795839843),(6019443967293,6063251330694)⟩],![⟨(7391484014559,7466331251343),(8044965040320,8103513422692)⟩,⟨(3963581476109,4087755049880),(4546285765083,4667326394425)⟩,⟨(7391484014559,7466331251343),(8044965040320,8103513422692)⟩],⟨(11831753697523,11836573377345),(17256572562451,17279385022343)⟩⟩,⟨![⟨(25966896131,28272023774),(118597105528,126353511839)⟩,⟨(24146888494,26317757092),(113162119400,120643893089)⟩,⟨(49256367650242,50407837767194),(60192863137027,61779267564277)⟩],![⟨(779640341759,848850404121),(1494869156914,1592635561131)⟩,⟨(755734199097,823676685328),(1465115585578,1561982481437)⟩,⟨(19544965773547,20001870029764),(21263505101073,21823912379832)⟩],⟨(153096859212518,154111642449102),(226683126237033,228402619340867)⟩⟩,⟨![⟨(4939774963704,4989795839843),(6019443967293,6063251330694)⟩,⟨(4939774963704,4989795839843),(6019443967293,6063251330694)⟩,⟨(1153997434890,1190150592453),(1589274949900,1631587917029)⟩],![⟨(7391484014559,7466331251343),(8044965040320,8103513422692)⟩,⟨(7391484014559,7466331251343),(8044965040320,8103513422692)⟩,⟨(3963581476109,4087755049880),(4546285765083,4667326394425)⟩],⟨(11831753697523,11836573377345),(17256572562451,17279385022343)⟩⟩,⟨![⟨(25966896131,28272023774),(118597105528,126353511839)⟩,⟨(49256367650242,50407837767194),(60192863137027,61779267564277)⟩,⟨(24146888494,26317757092),(113162119400,120643893089)⟩],![⟨(779640341759,848850404121),(1494869156914,1592635561131)⟩,⟨(19544965773547,20001870029764),(21263505101073,21823912379832)⟩,⟨(755734199097,823676685328),(1465115585578,1561982481437)⟩],⟨(153096859212518,154111642449102),(226683126237033,228402619340867)⟩⟩,⟨![⟨(54530095921672,55887173989951),(66261163236361,68102234371947)⟩,⟨(55088387157,59337689022),(196579973677,207930061958)⟩,⟨(55088387157,59337689022),(196579973677,207930061958)⟩],![⟨(20398618119189,20906273878912),(22139451113087,22754597337683)⟩,⟨(1076174957458,1159186867715),(1856349255747,1963530712402)⟩,⟨(1076174957458,1159186867715),(1856349255747,1963530712402)⟩],⟨(182496219950454,183784024217757),(268749802791316,270900025337437)⟩⟩,⟨![⟨(9999999999999,10000000000002),(16034606188814,16144706620474)⟩,⟨(9869364081350,9871218239664),(15854416108821,15960664940616)⟩,⟨(9869364081350,9871218239664),(15854416108821,15960664940616)⟩],![⟨(9999999999999,10000000000002),(12195059466209,12278795935663)⟩,⟨(9943802767379,9945670910495),(12137273001121,12218611290005)⟩,⟨(9943802767379,9945670910495),(12137273001121,12218611290005)⟩],⟨(64483690704272,64775356715068),(146569069438734,147525018437516)⟩⟩]
  eps := ![![(6773/100000:ℚ),(6773/100000:ℚ),(203/5000:ℚ)],![(2501/50000:ℚ),(729/20000:ℚ),(2501/50000:ℚ)],![(26379/100000:ℚ),(693/12500:ℚ),(1387/25000:ℚ)],![(729/20000:ℚ),(2501/50000:ℚ),(2501/50000:ℚ)],![(693/12500:ℚ),(26379/100000:ℚ),(1387/25000:ℚ)],![(5349/100000:ℚ),(5349/100000:ℚ),(688/3125:ℚ)],![(7903/100000:ℚ),(7903/100000:ℚ),(7917/100000:ℚ)]]

private def path33_1 : TransverseBlockModel where
  bounds := ![![⟨(-69/100:ℚ),(-7/12:ℚ)⟩,⟨(18/25:ℚ),(327/400:ℚ)⟩,⟨(18/25:ℚ),(327/400:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-241/400:ℚ),(-21/40:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(1/8:ℚ),(119/400:ℚ)⟩,⟨(47/400:ℚ),(29/100:ℚ)⟩,⟨(307/200:ℚ),(69/40:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-241/400:ℚ),(-21/40:ℚ)⟩],![⟨(1/8:ℚ),(119/400:ℚ)⟩,⟨(307/200:ℚ),(69/40:ℚ)⟩,⟨(47/400:ℚ),(29/100:ℚ)⟩],![⟨(163/100:ℚ),(91/50:ℚ)⟩,⟨(17/80:ℚ),(77/200:ℚ)⟩,⟨(17/80:ℚ),(77/200:ℚ)⟩],![⟨(47/50:ℚ),(483/400:ℚ)⟩,⟨(373/400:ℚ),(6/5:ℚ)⟩,⟨(373/400:ℚ),(6/5:ℚ)⟩]]
  powers := ![⟨![⟨(1516033433033,1557445790268),(2728800698582,2779901213048)⟩,⟨(3167114302370,3219564371149),(4939774963704,4989795839843)⟩,⟨(3167114302370,3219564371149),(4939774963704,4989795839843)⟩],![⟨(4455281925650,4576983546907),(5731570465412,5838901938767)⟩,⟨(6109402589450,6210579419653),(7391484014559,7466331251343)⟩,⟨(6109402589450,6210579419653),(7391484014559,7466331251343)⟩],⟨(6603913954937,6610535903471),(15170171015768,15185486508477)⟩⟩,⟨![⟨(4887104556584,4937348129574),(7188609179508,7222587359990)⟩,⟨(1048473750361,1082803365012),(1697655947800,1741212702656)⟩,⟨(4887104556584,4937348129574),(7188609179508,7222587359990)⟩],![⟨(7357604059745,7433246459519),(8680846732893,8721878227255)⟩,⟨(3803986395873,3928538285754),(4676657627247,4796646621525)⟩,⟨(7357604059745,7433246459519),(8680846732893,8721878227255)⟩],⟨(11447686055338,11451434262202),(22786451252242,22831936029019)⟩⟩,⟨![⟨(6905339659,7661954083),(143616518736,152591396174)⟩,⟨(5560739276,6189144749),(131338784480,139724670057)⟩,⟨(43860533542135,44810452486185),(65602802571335,67415824126423)⟩],![⟨(441941738240,490365061187),(1622670927051,1724074810222)⟩,⟨(402769707772,448285721868),(1561697794068,1661411058930)⟩,⟨(18614747548359,19017900449315),(22046730542771,22656021550574)⟩],⟨(125386420259155,126156521514336),(263339675260791,265433542014580)⟩⟩,⟨![⟨(4887104556584,4937348129574),(7188609179508,7222587359990)⟩,⟨(4887104556584,4937348129574),(7188609179508,7222587359990)⟩,⟨(1048473750361,1082803365012),(1697655947800,1741212702656)⟩],![⟨(7357604059745,7433246459519),(8680846732893,8721878227255)⟩,⟨(7357604059745,7433246459519),(8680846732893,8721878227255)⟩,⟨(3803986395873,3928538285754),(4676657627247,4796646621525)⟩],⟨(11447686055338,11451434262202),(22786451252242,22831936029019)⟩⟩,⟨![⟨(6905339659,7661954083),(143616518736,152591396174)⟩,⟨(43860533542135,44810452486185),(65602802571335,67415824126423)⟩,⟨(5560739276,6189144749),(131338784480,139724670057)⟩],![⟨(441941738240,490365061187),(1622670927051,1724074810222)⟩,⟨(18614747548359,19017900449315),(22046730542771,22656021550574)⟩,⟨(402769707772,448285721868),(1561697794068,1661411058930)⟩],⟨(125386420259155,126156521514336),(263339675260791,265433542014580)⟩⟩,⟨![⟨(53956930452858,55291276357267),(78930760733354,81329828770100)⟩,⟨(44234005778,47795644657),(354089096163,371397962455)⟩,⟨(44234005778,47795644657),(354089096163,371397962455)⟩],![⟨(20308227804154,20810446895732),(23828873545873,24553142365084)⟩,⟨(979576598586,1058450262261),(2388862176852,2505636447658)⟩,⟨(979576598586,1058450262261),(2388862176852,2505636447658)⟩],⟨(179111558776979,180367302877114),(365941466272883,369145113760071)⟩⟩,⟨![⟨(8052810653383,8077762777064),(19165079759919,19346614944435)⟩,⟨(7830165503414,7857574360222),(18757514846480,18929291587380)⟩,⟨(7830165503414,7857574360222),(18757514846480,18929291587380)⟩],![⟨(9113638131941,9141877294097),(13144266388843,13268771314162)⟩,⟨(9004783190753,9036303701137),(13026051976722,13145341380125)⟩,⟨(9004783190753,9036303701137),(13026051976722,13145341380125)⟩],⟨(43781002310902,43937814384949),(197389691398558,198820355920480)⟩⟩]
  eps := ![![(2069/20000:ℚ),(2069/20000:ℚ),(8187/100000:ℚ)],![(4251/50000:ℚ),(711/10000:ℚ),(4251/50000:ℚ)],![(6363/12500:ℚ),(2089/20000:ℚ),(523/5000:ℚ)],![(711/10000:ℚ),(4251/50000:ℚ),(4251/50000:ℚ)],![(2089/20000:ℚ),(6363/12500:ℚ),(523/5000:ℚ)],![(973/10000:ℚ),(973/10000:ℚ),(35359/100000:ℚ)],![(7217/50000:ℚ),(7217/50000:ℚ),(2897/20000:ℚ)]]

private def path33 : Fin 2 → TransverseBlockModel := ![path33_0,path33_1]

private def cell33 : TransverseTaylorCell 2 where
  path := path33
  rounded := ![![23391755864,11137367683,9465523964,6714452545,6757940072,2282658644,2461253362],![11137367683,22274735366,5033730063,-468412775,6579345354,4565317288,-2014028067],![9465523964,5033730063,19945278848,-679948285,9103023012,10264652329,21328133990],![6714452545,-468412775,-679948285,31961949136,15603754415,22281322617,26844072874],![6757940072,6579345354,9103023012,15603754415,31699561882,4540272754,32993330710],![2282658644,4565317288,10264652329,22281322617,4540272754,32545974946,28005702192],![2461253362,-2014028067,21328133990,26844072874,32993330710,28005702192,55164991319]]

private theorem cell33_valid : (cell33).ShiftValid P K 2282194667 := by
  refine TransverseTaylorCell.shiftValid_of_upper_rounding ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

private def spatial33 : Fin 3 → Fin 3 → RatInterval := ![![⟨(-69/100:ℚ),(-49/80:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-241/400:ℚ),(-21/40:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-241/400:ℚ),(-21/40:ℚ)⟩]]

private theorem spatial33_matches : ∀ a b, spatial33 a b =
    transverseDiagMeanContractBox (transverseMeanContractBox (seedBox 33) M) D a b := by
  decide +kernel

private theorem cell33_path_matches : ∀ (j : Fin 2) (r : Fin 7) (l : Fin 3),
    ((cell33).path j).bounds r l =
      transverseCoupledDiagonalPathBlocks spatial33 D M (transverseMeshInterval j) r l := by
  decide +kernel

theorem seed33_slack : SeedSlack 33 := by
  intro p k hp hk Y hY hM hD hBox
  have hp₂ : 2<p := (by norm_num [P] : (2:ℝ)<P.lo).trans_le hp.1
  have hLeaf (a b : Fin 3) : (spatial33 a b).Contains (Y a b) := by
    rw [spatial33_matches]
    exact transverseDiagMeanContractBox_contains (transverseMeanContractBox_contains hY hM) hD a b
  apply TransverseTaylorCell.sound_shifted (c:=cell33) (P:=P) (K:=K)
    (by norm_num) cell33_valid hp hk hp₂ (by norm_num) (by norm_num) (by norm_num) hBox
  · exact (seamTransverseSquares_le_box hBox).trans (by norm_num : _≤((12339/160000:ℚ):ℝ))
  · norm_num [P,budget,transverseScale]
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro j t ht r l
    rw [cell33_path_matches]
    have ht' : (transverseMeshInterval j).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(j.val:ℝ)/((2:ℕ):ℝ) := by positivity
    have right : ((j.val+1:ℕ):ℝ)/((2:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt j.isLt)
    exact transverseCoupledDiagonalPathBlocks_contains hLeaf hM hD ht'
      (left.trans ht.1) (ht.2.trans right) r l


theorem seed34_slack : SeedSlack 34 := by
  intro p k hp hk Y hY hM hD hBox
  exact ((by decide +kernel : ¬transverseDiagMeanBoxAdmissible (seedBox 34) D)
    (transverseDiagMeanBoxAdmissible_of_contains hY hD)).elim


theorem seed35_slack : SeedSlack 35 := by
  intro p k hp hk Y hY hM hD hBox
  exact ((by decide +kernel : ¬transverseDiagMeanBoxAdmissible (seedBox 35) D)
    (transverseDiagMeanBoxAdmissible_of_contains hY hD)).elim


theorem seed36_slack : SeedSlack 36 := by
  intro p k hp hk Y hY hM hD hBox
  exact ((by decide +kernel : ¬transverseDiagMeanBoxAdmissible (seedBox 36) D)
    (transverseDiagMeanBoxAdmissible_of_contains hY hD)).elim


theorem seed37_slack : SeedSlack 37 := by
  intro p k hp hk Y hY hM hD hBox
  exact ((by decide +kernel : ¬transverseDiagMeanBoxAdmissible (seedBox 37) D)
    (transverseDiagMeanBoxAdmissible_of_contains hY hD)).elim


theorem seed38_slack : SeedSlack 38 := by
  intro p k hp hk Y hY hM hD hBox
  exact ((by decide +kernel : ¬transverseDiagMeanBoxAdmissible (seedBox 38) D)
    (transverseDiagMeanBoxAdmissible_of_contains hY hD)).elim

private def path39_0 : TransverseBlockModel where
  bounds := ![![⟨(-69/100:ℚ),(-133/240:ℚ)⟩,⟨(3/4:ℚ),(41/50:ℚ)⟩,⟨(41/50:ℚ),(91/100:ℚ)⟩],![⟨(3/4:ℚ),(41/50:ℚ)⟩,⟨(-241/400:ℚ),(-21/40:ℚ)⟩,⟨(3/4:ℚ),(41/50:ℚ)⟩],![⟨(3/50:ℚ),(319/1200:ℚ)⟩,⟨(59/400:ℚ),(29/100:ℚ)⟩,⟨(41/25:ℚ),(69/40:ℚ)⟩],![⟨(3/4:ℚ),(41/50:ℚ)⟩,⟨(3/4:ℚ),(41/50:ℚ)⟩,⟨(-241/400:ℚ),(-21/40:ℚ)⟩],![⟨(3/50:ℚ),(319/1200:ℚ)⟩,⟨(313/200:ℚ),(41/25:ℚ)⟩,⟨(6/25:ℚ),(77/200:ℚ)⟩],![⟨(313/200:ℚ),(41/25:ℚ)⟩,⟨(59/400:ℚ),(29/100:ℚ)⟩,⟨(59/400:ℚ),(29/100:ℚ)⟩],![⟨(7/8:ℚ),(1303/1200:ℚ)⟩,⟨(77/80:ℚ),(221/200:ℚ)⟩,⟨(423/400:ℚ),(6/5:ℚ)⟩]]
  powers := ![⟨![⟨(1266897261530,1304846357113),(2728800698582,2779901213048)⟩,⟨(3653544672214,3706477419779),(4992849592843,5042637982593)⟩,⟨(4992849592843,5042637982593),(7188609179508,7222587359990)⟩],![⟨(4125348084358,4248920242503),(5731570465412,5838901938767)⟩,⟨(6495190528382,6589293190716),(7425415813271,7499461604094)⟩,⟨(7425415813271,7499461604094),(8680846732893,8721878227255)⟩],⟨(9851817591619,9852172861417),(20108172626371,20142212029297)⟩⟩,⟨![⟨(3653544672214,3706477419779),(4992849592843,5042637982593)⟩,⟨(1048473750361,1082803365012),(1697655947800,1741212702656)⟩,⟨(3653544672214,3706477419779),(4992849592843,5042637982593)⟩],![⟨(6495190528382,6589293190716),(7425415813271,7499461604094)⟩,⟨(3803986395873,3928538285754),(4676657627247,4796646621525)⟩,⟨(6495190528382,6589293190716),(7425415813271,7499461604094)⟩],⟨(7349268200616,7354737528430),(13322754064890,13332011862116)⟩⟩,⟨![⟨(529089783,609006341),(96857449663,103490993870)⟩,⟨(12324578378,13562272623),(131338784480,139724670057)⟩,⟨(55107571875670,56487644872719),(65602802571335,67415824126423)⟩],![⟨(146969384565,169168427774),(1370610818650,1464480804737)⟩,⟨(566484498904,623373633856),(1561697794068,1661411058930)⟩,⟨(20489132910346,21002247498781),(22046730542771,22656021550574)⟩],⟨(185247312982120,186561289315205),(263013176506156,265103650858279)⟩⟩,⟨![⟨(3653544672214,3706477419779),(4992849592843,5042637982593)⟩,⟨(3653544672214,3706477419779),(4992849592843,5042637982593)⟩,⟨(1048473750361,1082803365012),(1697655947800,1741212702656)⟩],![⟨(6495190528382,6589293190716),(7425415813271,7499461604094)⟩,⟨(6495190528382,6589293190716),(7425415813271,7499461604094)⟩,⟨(3803986395873,3928538285754),(4676657627247,4796646621525)⟩],⟨(7349268200616,7354737528430),(13322754064890,13332011862116)⟩⟩,⟨![⟨(529089783,609006341),(96857449663,103490993870)⟩,⟨(46889378836591,47951279113856),(55107571875670,56487644872719)⟩,⟨(67723492407,72732544931),(354089096163,371397962455)⟩],![⟨(146969384565,169168427774),(1370610818650,1464480804737)⟩,⟨(19144577912029,19578143745004),(20489132910346,21002247498781)⟩,⟨(1175755076534,1262717793910),(2388862176852,2505636447658)⟩],⟨(140836401854880,141741267830956),(195959899412607,197376726550147)⟩⟩,⟨![⟨(46889378836591,47951279113856),(55107571875670,56487644872719)⟩,⟨(12324578378,13562272623),(131338784480,139724670057)⟩,⟨(12324578378,13562272623),(131338784480,139724670057)⟩],![⟨(19144577912029,19578143745004),(20489132910346,21002247498781)⟩,⟨(566484498904,623373633856),(1561697794068,1661411058930)⟩,⟨(566484498904,623373633856),(1561697794068,1661411058930)⟩],⟨(140612829018918,141515714169132),(194811497667616,196217229147714)⟩⟩,⟨![⟨(6266545330386,6308524338581),(13285653922862,13340468872252)⟩,⟨(8747875300849,8764609005501),(14112366907950,14182995760357)⟩,⟨(12127388694847,12161336800875),(18757514846480,18929291587380)⟩],![⟨(8184875533566,8239705258554),(11268253171541,11314744577301)⟩,⟨(9442806868854,9460869899681),(11557803409389,11615647313001)⟩,⟨(10844425393176,10874782109888),(13026051976722,13145341380125)⟩],⟨(55155037729343,55383550239511),(138256739863735,139138803436445)⟩⟩]
  eps := ![![(10577/100000:ℚ),(2179/20000:ℚ),(3127/50000:ℚ)],![(389/5000:ℚ),(1439/25000:ℚ),(389/5000:ℚ)],![(6949/12500:ℚ),(1011/12500:ℚ),(6293/100000:ℚ)],![(1439/25000:ℚ),(389/5000:ℚ),(389/5000:ℚ)],![(511/6250:ℚ),(44111/100000:ℚ),(39/625:ℚ)],![(6293/100000:ℚ),(6293/100000:ℚ),(9973/25000:ℚ)],![(10127/100000:ℚ),(302/3125:ℚ),(7607/100000:ℚ)]]

private def path39 : Fin 1 → TransverseBlockModel := ![path39_0]

private def cell39 : TransverseTaylorCell 1 where
  path := path39
  rounded := ![![5226368918,2785042794,2020251195,1819193327,1961726403,268451236,738639851],![2785042794,5928249515,1228545722,-109218636,1600177916,585515580,-685513860],![2020251195,1228545722,4532271538,220301732,2301884194,2518351494,5073719648],![1819193327,-109218636,220301732,6712832581,3765399697,5717106296,6394415217],![1961726403,1600177916,2301884194,3765399697,7786398161,1362024901,7893394616],![268451236,585515580,2518351494,5717106296,1362024901,8387451149,6761368336],![738639851,-685513860,5073719648,6394415217,7893394616,6761368336,13095282798]]

private theorem cell39_valid : (cell39).ShiftValid P K 570548666 := by
  refine TransverseTaylorCell.shiftValid_of_upper_rounding ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

private def spatial39 : Fin 3 → Fin 3 → RatInterval := ![![⟨(-69/100:ℚ),(-49/80:ℚ)⟩,⟨(3/4:ℚ),(163/200:ℚ)⟩,⟨(169/200:ℚ),(91/100:ℚ)⟩],![⟨(3/4:ℚ),(163/200:ℚ)⟩,⟨(-241/400:ℚ),(-21/40:ℚ)⟩,⟨(3/4:ℚ),(163/200:ℚ)⟩],![⟨(3/4:ℚ),(163/200:ℚ)⟩,⟨(3/4:ℚ),(163/200:ℚ)⟩,⟨(-241/400:ℚ),(-21/40:ℚ)⟩]]

private theorem spatial39_matches : ∀ a b, spatial39 a b =
    transverseDiagMeanContractBox (transverseMeanContractBox (seedBox 39) M) D a b := by
  decide +kernel

private theorem cell39_path_matches : ∀ (j : Fin 1) (r : Fin 7) (l : Fin 3),
    ((cell39).path j).bounds r l =
      transverseCoupledDiagonalPathBlocks spatial39 D M (transverseMeshInterval j) r l := by
  decide +kernel

theorem seed39_slack : SeedSlack 39 := by
  intro p k hp hk Y hY hM hD hBox
  have hp₂ : 2<p := (by norm_num [P] : (2:ℝ)<P.lo).trans_le hp.1
  have hLeaf (a b : Fin 3) : (spatial39 a b).Contains (Y a b) := by
    rw [spatial39_matches]
    exact transverseDiagMeanContractBox_contains (transverseMeanContractBox_contains hY hM) hD a b
  apply TransverseTaylorCell.sound_shifted (c:=cell39) (P:=P) (K:=K)
    (by norm_num) cell39_valid hp hk hp₂ (by norm_num) (by norm_num) (by norm_num) hBox
  · exact (seamTransverseSquares_le_box hBox).trans (by norm_num : _≤((12339/160000:ℚ):ℝ))
  · norm_num [P,budget,transverseScale]
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro j t ht r l
    rw [cell39_path_matches]
    have ht' : (transverseMeshInterval j).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(j.val:ℝ)/((1:ℕ):ℝ) := by positivity
    have right : ((j.val+1:ℕ):ℝ)/((1:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt j.isLt)
    exact transverseCoupledDiagonalPathBlocks_contains hLeaf hM hD ht'
      (left.trans ht.1) (ht.2.trans right) r l


theorem seed40_slack : SeedSlack 40 := by
  intro p k hp hk Y hY hM hD hBox
  exact ((by decide +kernel : ¬transverseDiagMeanBoxAdmissible (seedBox 40) D)
    (transverseDiagMeanBoxAdmissible_of_contains hY hD)).elim

private def path41_0 : TransverseBlockModel where
  bounds := ![![⟨(-127/200:ℚ),(-133/240:ℚ)⟩,⟨(77/100:ℚ),(41/50:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩],![⟨(77/100:ℚ),(41/50:ℚ)⟩,⟨(-473/800:ℚ),(-259/480:ℚ)⟩,⟨(77/100:ℚ),(41/50:ℚ)⟩],![⟨(27/200:ℚ),(319/1200:ℚ)⟩,⟨(143/800:ℚ),(667/2400:ℚ)⟩,⟨(641/400:ℚ),(673/400:ℚ)⟩],![⟨(77/100:ℚ),(41/50:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(-473/800:ℚ),(-259/480:ℚ)⟩],![⟨(27/200:ℚ),(319/1200:ℚ)⟩,⟨(641/400:ℚ),(673/400:ℚ)⟩,⟨(181/800:ℚ),(781/2400:ℚ)⟩],![⟨(311/200:ℚ),(41/25:ℚ)⟩,⟨(181/800:ℚ),(781/2400:ℚ)⟩,⟨(143/800:ℚ),(667/2400:ℚ)⟩],![⟨(23/25:ℚ),(1303/1200:ℚ)⟩,⟨(809/800:ℚ),(2743/2400:ℚ)⟩,⟨(809/800:ℚ),(2743/2400:ℚ)⟩]]
  powers := ![⟨![⟨(1266897261530,1304846357113),(2040365814636,2087225405231)⟩,⟨(4006060816668,4058756543911),(4992849592843,5042637982593)⟩,⟨(4939774963704,4989795839843),(6019443967293,6063251330694)⟩],![⟨(4125348084358,4248920242503),(5060117340535,5176329357630)⟩,⟨(6756722578290,6845600512583),(7425415813271,7499461604094)⟩,⟨(7391484014559,7466331251343),(8044965040320,8103513422692)⟩],⟨(10366546742146,10367450374654),(16062435286911,16080876760718)⟩⟩,⟨![⟨(4006060816668,4058756543911),(4992849592843,5042637982593)⟩,⟨(1153997434890,1190150592453),(1589274949900,1631587917029)⟩,⟨(4006060816668,4058756543911),(4992849592843,5042637982593)⟩],![⟨(6756722578290,6845600512583),(7425415813271,7499461604094)⟩,⟨(3963581476109,4087755049880),(4546285765083,4667326394425)⟩,⟨(6756722578290,6845600512583),(7425415813271,7499461604094)⟩],⟨(8613410260347,8616516324394),(13112256625396,13120862178037)⟩⟩,⟨![⟨(9039994987,9991978741),(96857449663,103490993870)⟩,⟨(24146888494,26317757092),(113162119400,120643893089)⟩,⟨(50880718065141,52094651093569),(60192863137027,61779267564277)⟩],![⟨(496021672912,548256720979),(1370610818650,1464480804737)⟩,⟨(755734199097,823676685328),(1465115585578,1561982481437)⟩,⟨(19813315510871,20286029714130),(21263505101073,21823912379832)⟩],⟨(161730785846614,162824425912954),(226540255365301,228258316281295)⟩⟩,⟨![⟨(4006060816668,4058756543911),(4992849592843,5042637982593)⟩,⟨(4939774963704,4989795839843),(6019443967293,6063251330694)⟩,⟨(1153997434890,1190150592453),(1589274949900,1631587917029)⟩],![⟨(6756722578290,6845600512583),(7425415813271,7499461604094)⟩,⟨(7391484014559,7466331251343),(8044965040320,8103513422692)⟩,⟨(3963581476109,4087755049880),(4546285765083,4667326394425)⟩],⟨(10171333886332,10171752280751),(15125435181796,15140597241978)⟩⟩,⟨![⟨(9039994987,9991978741),(96857449663,103490993870)⟩,⟨(50880718065141,52094651093569),(60192863137027,61779267564277)⟩,⟨(55088387157,59337689022),(196579973677,207930061958)⟩],![⟨(496021672912,548256720979),(1370610818650,1464480804737)⟩,⟨(19813315510871,20286029714130),(21263505101073,21823912379832)⟩,⟨(1076174957458,1159186867715),(1856349255747,1963530712402)⟩],⟨(161898907731248,162994094695832),(227085919254516,228809451282305)⟩⟩,⟨![⟨(45863781220783,46887424384368),(55107571875670,56487644872719)⟩,⟨(55088387157,59337689022),(196579973677,207930061958)⟩,⟨(24146888494,26317757092),(113162119400,120643893089)⟩],![⟨(18967455349213,19390793885245),(20489132910346,21002247498781)⟩,⟨(1076174957458,1159186867715),(1856349255747,1963530712402)⟩,⟨(755734199097,823676685328),(1465115585578,1561982481437)⟩],⟨(135672344462171,136531681694796),(195099889801481,196508406123703)⟩⟩,⟨![⟨(7468912914449,7500116412995),(13285653922862,13340468872252)⟩,⟨(10393502968778,10399318299367),(15854416108821,15960664940616)⟩,⟨(10393502968778,10399318299367),(15854416108821,15960664940616)⟩],![⟨(8824330002894,8861196140117),(11268253171541,11314744577301)⟩,⟨(10163537062219,10169223723217),(12137273001121,12218611290005)⟩,⟨(10163537062219,10169223723217),(12137273001121,12218611290005)⟩],⟨(59082996256788,59337665961046),(132250227410923,133079657073616)⟩⟩]
  eps := ![![(6773/100000:ℚ),(643/10000:ℚ),(769/20000:ℚ)],![(1061/20000:ℚ),(203/5000:ℚ),(1061/20000:ℚ)],![(2051/6250:ℚ),(5991/100000:ℚ),(1017/20000:ℚ)],![(769/20000:ℚ),(1061/20000:ℚ),(2501/50000:ℚ)],![(5991/100000:ℚ),(2939/10000:ℚ),(1259/25000:ℚ)],![(5319/100000:ℚ),(1343/25000:ℚ),(24037/100000:ℚ)],![(258/3125:ℚ),(258/3125:ℚ),(3529/50000:ℚ)]]

private def path41_1 : TransverseBlockModel where
  bounds := ![![⟨(-69/100:ℚ),(-7/12:ℚ)⟩,⟨(18/25:ℚ),(327/400:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(18/25:ℚ),(327/400:ℚ)⟩,⟨(-241/400:ℚ),(-21/40:ℚ)⟩,⟨(18/25:ℚ),(327/400:ℚ)⟩],![⟨(3/100:ℚ),(281/1200:ℚ)⟩,⟨(47/400:ℚ),(29/100:ℚ)⟩,⟨(313/200:ℚ),(69/40:ℚ)⟩],![⟨(18/25:ℚ),(327/400:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-241/400:ℚ),(-21/40:ℚ)⟩],![⟨(3/100:ℚ),(281/1200:ℚ)⟩,⟨(313/200:ℚ),(69/40:ℚ)⟩,⟨(17/80:ℚ),(77/200:ℚ)⟩],![⟨(147/100:ℚ),(327/200:ℚ)⟩,⟨(17/80:ℚ),(77/200:ℚ)⟩,⟨(47/400:ℚ),(29/100:ℚ)⟩],![⟨(39/50:ℚ),(631/600:ℚ)⟩,⟨(77/80:ℚ),(6/5:ℚ)⟩,⟨(77/80:ℚ),(6/5:ℚ)⟩]]
  powers := ![⟨![⟨(1516033433033,1557445790268),(2728800698582,2779901213048)⟩,⟨(3167114302370,3219564371149),(4939774963704,4989795839843)⟩,⟨(4887104556584,4937348129574),(7188609179508,7222587359990)⟩],![⟨(4455281925650,4576983546907),(5731570465412,5838901938767)⟩,⟨(6109402589450,6210579419653),(7391484014559,7466331251343)⟩,⟨(7357604059745,7433246459519),(8680846732893,8721878227255)⟩],⟨(9274643701851,9276330785276),(19987544671470,20021088183306)⟩⟩,⟨![⟨(3167114302370,3219564371149),(4939774963704,4989795839843)⟩,⟨(1048473750361,1082803365012),(1697655947800,1741212702656)⟩,⟨(3167114302370,3219564371149),(4939774963704,4989795839843)⟩],![⟨(6109402589450,6210579419653),(7391484014559,7466331251343)⟩,⟨(3803986395873,3928538285754),(4676657627247,4796646621525)⟩,⟨(6109402589450,6210579419653),(7391484014559,7466331251343)⟩],⟨(5944063953967,5951537379268),(13119798897118,13128427679150)⟩⟩,⟨![⟨(46765370,55727343),(62135208286,66813081872)⟩,⟨(5560739276,6189144749),(131338784480,139724670057)⟩,⟨(46889378836591,47951279113856),(65602802571335,67415824126423)⟩],![⟨(51961524226,61919268828),(1133150541834,1218460225849)⟩,⟨(402769707772,448285721868),(1561697794068,1661411058930)⟩,⟨(19144577912029,19578143745004),(22046730542771,22656021550574)⟩],⟨(140515240849935,141417261653988),(262769392286622,264857334307786)⟩⟩,⟨![⟨(3167114302370,3219564371149),(4939774963704,4989795839843)⟩,⟨(4887104556584,4937348129574),(7188609179508,7222587359990)⟩,⟨(1048473750361,1082803365012),(1697655947800,1741212702656)⟩],![⟨(6109402589450,6210579419653),(7391484014559,7466331251343)⟩,⟨(7357604059745,7433246459519),(8680846732893,8721878227255)⟩,⟨(3803986395873,3928538285754),(4676657627247,4796646621525)⟩],⟨(8511488246589,8514802374612),(17678046469141,17702450375610)⟩⟩,⟨![⟨(46765370,55727343),(62135208286,66813081872)⟩,⟨(46889378836591,47951279113856),(65602802571335,67415824126423)⟩,⟨(44234005778,47795644657),(354089096163,371397962455)⟩],![⟨(51961524226,61919268828),(1133150541834,1218460225849)⟩,⟨(19144577912029,19578143745004),(22046730542771,22656021550574)⟩,⟨(979576598586,1058450262261),(2388862176852,2505636447658)⟩],⟨(140713470188783,141617246899117),(264310812821969,266414775780697)⟩⟩,⟨![⟨(37778508235088,38513294591879),(54530095921672,55887173989951)⟩,⟨(44234005778,47795644657),(354089096163,371397962455)⟩,⟨(5560739276,6189144749),(131338784480,139724670057)⟩],![⟨(17482765623160,17822802809885),(20398618119189,20906273878912)⟩,⟨(979576598586,1058450262261),(2388862176852,2505636447658)⟩,⟨(402769707772,448285721868),(1561697794068,1661411058930)⟩],⟨(97308453419324,97846024862527),(192652086731608,194036999255957)⟩⟩,⟨![⟨(4191129782636,4243521230228),(11898150980625,11928157941715)⟩,⟨(8747875300849,8764609005501),(18757514846480,18929291587380)⟩,⟨(8747875300849,8764609005501),(18757514846480,18929291587380)⟩],![⟨(6888773475734,6974886966186),(10757794844359,10784925844112)⟩,⟨(9442806868854,9460869899681),(13026051976722,13145341380125)⟩,⟨(9442806868854,9460869899681),(13026051976722,13145341380125)⟩],⟨(37579044902250,37699696889675),(155655853585580,156693887941328)⟩⟩]
  eps := ![![(2069/20000:ℚ),(479/5000:ℚ),(7609/100000:ℚ)],![(4631/50000:ℚ),(8187/100000:ℚ),(4631/50000:ℚ)],![(33957/50000:ℚ),(10499/100000:ℚ),(4743/50000:ℚ)],![(7609/100000:ℚ),(4631/50000:ℚ),(4251/50000:ℚ)],![(10499/100000:ℚ),(51641/100000:ℚ),(2327/25000:ℚ)],![(9977/100000:ℚ),(1273/12500:ℚ),(41673/100000:ℚ)],![(14703/100000:ℚ),(14703/100000:ℚ),(6341/50000:ℚ)]]

private def path41 : Fin 2 → TransverseBlockModel := ![path41_0,path41_1]

private def cell41 : TransverseTaylorCell 2 where
  path := path41
  rounded := ![![24622036158,11993039076,9392090059,7979786781,8104071377,2031072822,3907628443],![11993039076,24311975527,6766860143,711953866,8690102739,5007727880,-490312518],![9392090059,6766860143,19232978552,-2274932383,7512803655,8828921941,19457216118],![7979786781,711953866,-2274932383,29759965141,14195078970,21990220218,25503240533],![8104071377,8690102739,7512803655,14195078970,30737089859,3577467395,30926824973],![2031072822,5007727880,8828921941,21990220218,3577467395,33329380089,26756479057],![3907628443,-490312518,19457216118,25503240533,30926824973,26756479057,54429128764]]

private theorem cell41_valid : (cell41).ShiftValid P K 2282194667 := by
  refine TransverseTaylorCell.shiftValid_of_upper_rounding ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

private def spatial41 : Fin 3 → Fin 3 → RatInterval := ![![⟨(-69/100:ℚ),(-49/80:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(-241/400:ℚ),(-21/40:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩],![⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-241/400:ℚ),(-21/40:ℚ)⟩]]

private theorem spatial41_matches : ∀ a b, spatial41 a b =
    transverseDiagMeanContractBox (transverseMeanContractBox (seedBox 41) M) D a b := by
  decide +kernel

private theorem cell41_path_matches : ∀ (j : Fin 2) (r : Fin 7) (l : Fin 3),
    ((cell41).path j).bounds r l =
      transverseCoupledDiagonalPathBlocks spatial41 D M (transverseMeshInterval j) r l := by
  decide +kernel

theorem seed41_slack : SeedSlack 41 := by
  intro p k hp hk Y hY hM hD hBox
  have hp₂ : 2<p := (by norm_num [P] : (2:ℝ)<P.lo).trans_le hp.1
  have hLeaf (a b : Fin 3) : (spatial41 a b).Contains (Y a b) := by
    rw [spatial41_matches]
    exact transverseDiagMeanContractBox_contains (transverseMeanContractBox_contains hY hM) hD a b
  apply TransverseTaylorCell.sound_shifted (c:=cell41) (P:=P) (K:=K)
    (by norm_num) cell41_valid hp hk hp₂ (by norm_num) (by norm_num) (by norm_num) hBox
  · exact (seamTransverseSquares_le_box hBox).trans (by norm_num : _≤((12339/160000:ℚ):ℝ))
  · norm_num [P,budget,transverseScale]
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro j t ht r l
    rw [cell41_path_matches]
    have ht' : (transverseMeshInterval j).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(j.val:ℝ)/((2:ℕ):ℝ) := by positivity
    have right : ((j.val+1:ℕ):ℝ)/((2:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt j.isLt)
    exact transverseCoupledDiagonalPathBlocks_contains hLeaf hM hD ht'
      (left.trans ht.1) (ht.2.trans right) r l


theorem seed42_slack : SeedSlack 42 := by
  intro p k hp hk Y hY hM hD hBox
  exact ((by decide +kernel : ¬transverseDiagMeanBoxAdmissible (seedBox 42) D)
    (transverseDiagMeanBoxAdmissible_of_contains hY hD)).elim

private def path43_0 : TransverseBlockModel where
  bounds := ![![⟨(-127/200:ℚ),(-133/240:ℚ)⟩,⟨(77/100:ℚ),(41/50:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩],![⟨(77/100:ℚ),(41/50:ℚ)⟩,⟨(-473/800:ℚ),(-259/480:ℚ)⟩,⟨(77/100:ℚ),(41/50:ℚ)⟩],![⟨(27/200:ℚ),(319/1200:ℚ)⟩,⟨(143/800:ℚ),(667/2400:ℚ)⟩,⟨(641/400:ℚ),(673/400:ℚ)⟩],![⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(77/100:ℚ),(41/50:ℚ)⟩,⟨(-473/800:ℚ),(-259/480:ℚ)⟩],![⟨(73/400:ℚ),(169/600:ℚ)⟩,⟨(311/200:ℚ),(41/25:ℚ)⟩,⟨(181/800:ℚ),(781/2400:ℚ)⟩],![⟨(641/400:ℚ),(673/400:ℚ)⟩,⟨(143/800:ℚ),(667/2400:ℚ)⟩,⟨(143/800:ℚ),(667/2400:ℚ)⟩],![⟨(387/400:ℚ),(1319/1200:ℚ)⟩,⟨(771/800:ℚ),(2629/2400:ℚ)⟩,⟨(809/800:ℚ),(2743/2400:ℚ)⟩]]
  powers := ![⟨![⟨(1266897261530,1304846357113),(2040365814636,2087225405231)⟩,⟨(4006060816668,4058756543911),(4992849592843,5042637982593)⟩,⟨(4939774963704,4989795839843),(6019443967293,6063251330694)⟩],![⟨(4125348084358,4248920242503),(5060117340535,5176329357630)⟩,⟨(6756722578290,6845600512583),(7425415813271,7499461604094)⟩,⟨(7391484014559,7466331251343),(8044965040320,8103513422692)⟩],⟨(10366546742146,10367450374654),(16062435286911,16080876760718)⟩⟩,⟨![⟨(4006060816668,4058756543911),(4992849592843,5042637982593)⟩,⟨(1153997434890,1190150592453),(1589274949900,1631587917029)⟩,⟨(4006060816668,4058756543911),(4992849592843,5042637982593)⟩],![⟨(6756722578290,6845600512583),(7425415813271,7499461604094)⟩,⟨(3963581476109,4087755049880),(4546285765083,4667326394425)⟩,⟨(6756722578290,6845600512583),(7425415813271,7499461604094)⟩],⟨(8613410260347,8616516324394),(13112256625396,13120862178037)⟩⟩,⟨![⟨(9039994987,9991978741),(96857449663,103490993870)⟩,⟨(24146888494,26317757092),(113162119400,120643893089)⟩,⟨(50880718065141,52094651093569),(60192863137027,61779267564277)⟩],![⟨(496021672912,548256720979),(1370610818650,1464480804737)⟩,⟨(755734199097,823676685328),(1465115585578,1561982481437)⟩,⟨(19813315510871,20286029714130),(21263505101073,21823912379832)⟩],⟨(161730785846614,162824425912954),(226540255365301,228258316281295)⟩⟩,⟨![⟨(4939774963704,4989795839843),(6019443967293,6063251330694)⟩,⟨(4006060816668,4058756543911),(4992849592843,5042637982593)⟩,⟨(1153997434890,1190150592453),(1589274949900,1631587917029)⟩],![⟨(7391484014559,7466331251343),(8044965040320,8103513422692)⟩,⟨(6756722578290,6845600512583),(7425415813271,7499461604094)⟩,⟨(3963581476109,4087755049880),(4546285765083,4667326394425)⟩],⟨(10171333886332,10171752280751),(15125435181796,15140597241978)⟩⟩,⟨![⟨(25966896131,28272023774),(118597105528,126353511839)⟩,⟨(45863781220783,46887424384368),(55107571875670,56487644872719)⟩,⟨(55088387157,59337689022),(196579973677,207930061958)⟩],![⟨(779640341759,848850404121),(1494869156914,1592635561131)⟩,⟨(18967455349213,19390793885245),(20489132910346,21002247498781)⟩,⟨(1076174957458,1159186867715),(1856349255747,1963530712402)⟩],⟨(135681535912805,136540953760359),(195133420316114,196542260491488)⟩⟩,⟨![⟨(50880718065141,52094651093569),(60192863137027,61779267564277)⟩,⟨(24146888494,26317757092),(113162119400,120643893089)⟩,⟨(24146888494,26317757092),(113162119400,120643893089)⟩],![⟨(19813315510871,20286029714130),(21263505101073,21823912379832)⟩,⟨(755734199097,823676685328),(1465115585578,1561982481437)⟩,⟨(755734199097,823676685328),(1465115585578,1561982481437)⟩],⟨(161812860701795,162907255889840),(226647442576873,228366577954517)⟩⟩,⟨![⟨(8907963070404,8922691122374),(13857000919060,13922666594941)⟩,⟨(8787702962759,8803941521113),(13694580655080,13757125696822)⟩,⟨(10393502968778,10399318299367),(15854416108821,15960664940616)⟩],![⟨(9516482658392,9532216811088),(11469438229415,11523789702560)⟩,⟨(9461207918306,9478691028231),(11412743308465,11464866883812)⟩,⟨(10163537062219,10169223723217),(12137273001121,12218611290005)⟩],⟨(58487964785400,58738630046691),(124252011203857,125012394065489)⟩⟩]
  eps := ![![(6773/100000:ℚ),(643/10000:ℚ),(769/20000:ℚ)],![(1061/20000:ℚ),(203/5000:ℚ),(1061/20000:ℚ)],![(2051/6250:ℚ),(5991/100000:ℚ),(1017/20000:ℚ)],![(769/20000:ℚ),(2501/50000:ℚ),(1061/20000:ℚ)],![(671/12500:ℚ),(5967/25000:ℚ),(5319/100000:ℚ)],![(1017/20000:ℚ),(1017/20000:ℚ),(6649/25000:ℚ)],![(737/10000:ℚ),(1801/25000:ℚ),(451/6250:ℚ)]]

private def path43_1 : TransverseBlockModel where
  bounds := ![![⟨(-69/100:ℚ),(-7/12:ℚ)⟩,⟨(18/25:ℚ),(327/400:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(18/25:ℚ),(327/400:ℚ)⟩,⟨(-241/400:ℚ),(-21/40:ℚ)⟩,⟨(18/25:ℚ),(327/400:ℚ)⟩],![⟨(3/100:ℚ),(281/1200:ℚ)⟩,⟨(47/400:ℚ),(29/100:ℚ)⟩,⟨(313/200:ℚ),(69/40:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(18/25:ℚ),(327/400:ℚ)⟩,⟨(-241/400:ℚ),(-21/40:ℚ)⟩],![⟨(1/8:ℚ),(119/400:ℚ)⟩,⟨(147/100:ℚ),(327/200:ℚ)⟩,⟨(17/80:ℚ),(77/200:ℚ)⟩],![⟨(313/200:ℚ),(69/40:ℚ)⟩,⟨(47/400:ℚ),(29/100:ℚ)⟩,⟨(47/400:ℚ),(29/100:ℚ)⟩],![⟨(7/8:ℚ),(89/80:ℚ)⟩,⟨(347/400:ℚ),(221/200:ℚ)⟩,⟨(77/80:ℚ),(6/5:ℚ)⟩]]
  powers := ![⟨![⟨(1516033433033,1557445790268),(2728800698582,2779901213048)⟩,⟨(3167114302370,3219564371149),(4939774963704,4989795839843)⟩,⟨(4887104556584,4937348129574),(7188609179508,7222587359990)⟩],![⟨(4455281925650,4576983546907),(5731570465412,5838901938767)⟩,⟨(6109402589450,6210579419653),(7391484014559,7466331251343)⟩,⟨(7357604059745,7433246459519),(8680846732893,8721878227255)⟩],⟨(9274643701851,9276330785276),(19987544671470,20021088183306)⟩⟩,⟨![⟨(3167114302370,3219564371149),(4939774963704,4989795839843)⟩,⟨(1048473750361,1082803365012),(1697655947800,1741212702656)⟩,⟨(3167114302370,3219564371149),(4939774963704,4989795839843)⟩],![⟨(6109402589450,6210579419653),(7391484014559,7466331251343)⟩,⟨(3803986395873,3928538285754),(4676657627247,4796646621525)⟩,⟨(6109402589450,6210579419653),(7391484014559,7466331251343)⟩],⟨(5944063953967,5951537379268),(13119798897118,13128427679150)⟩⟩,⟨![⟨(46765370,55727343),(62135208286,66813081872)⟩,⟨(5560739276,6189144749),(131338784480,139724670057)⟩,⟨(46889378836591,47951279113856),(65602802571335,67415824126423)⟩],![⟨(51961524226,61919268828),(1133150541834,1218460225849)⟩,⟨(402769707772,448285721868),(1561697794068,1661411058930)⟩,⟨(19144577912029,19578143745004),(22046730542771,22656021550574)⟩],⟨(140515240849935,141417261653988),(262769392286622,264857334307786)⟩⟩,⟨![⟨(4887104556584,4937348129574),(7188609179508,7222587359990)⟩,⟨(3167114302370,3219564371149),(4939774963704,4989795839843)⟩,⟨(1048473750361,1082803365012),(1697655947800,1741212702656)⟩],![⟨(7357604059745,7433246459519),(8680846732893,8721878227255)⟩,⟨(6109402589450,6210579419653),(7391484014559,7466331251343)⟩,⟨(3803986395873,3928538285754),(4676657627247,4796646621525)⟩],⟨(8511488246589,8514802374612),(17678046469141,17702450375610)⟩⟩,⟨![⟨(6905339659,7661954083),(143616518736,152591396174)⟩,⟨(37778508235088,38513294591879),(54530095921672,55887173989951)⟩,⟨(44234005778,47795644657),(354089096163,371397962455)⟩],![⟨(441941738240,490365061187),(1622670927051,1724074810222)⟩,⟨(17482765623160,17822802809885),(20398618119189,20906273878912)⟩,⟨(979576598586,1058450262261),(2388862176852,2505636447658)⟩],⟨(97314368563570,97851987086378),(192727256615896,194112892865491)⟩⟩,⟨![⟨(46889378836591,47951279113856),(65602802571335,67415824126423)⟩,⟨(5560739276,6189144749),(131338784480,139724670057)⟩,⟨(5560739276,6189144749),(131338784480,139724670057)⟩],![⟨(19144577912029,19578143745004),(22046730542771,22656021550574)⟩,⟨(402769707772,448285721868),(1561697794068,1661411058930)⟩,⟨(402769707772,448285721868),(1561697794068,1661411058930)⟩],⟨(140543496985967,141445768039837),(263254100227167,265347077739675)⟩⟩,⟨![⟨(6266545330386,6308524338581),(14445582795668,14522790377582)⟩,⟨(6080554593959,6123922951336),(14112366907950,14182995760357)⟩,⟨(8747875300849,8764609005501),(18757514846480,18929291587380)⟩],![⟨(8184875533566,8239705258554),(11671724516131,11734106604788)⟩,⟨(8079867244422,8137495305282),(11557803409389,11615647313001)⟩,⟨(9442806868854,9460869899681),(13026051976722,13145341380125)⟩],⟨(35842071849756,35953027114827),(144328870190274,145264790668583)⟩⟩]
  eps := ![![(2069/20000:ℚ),(479/5000:ℚ),(7609/100000:ℚ)],![(4631/50000:ℚ),(8187/100000:ℚ),(4631/50000:ℚ)],![(33957/50000:ℚ),(10499/100000:ℚ),(4743/50000:ℚ)],![(7609/100000:ℚ),(4251/50000:ℚ),(4631/50000:ℚ)],![(1271/12500:ℚ),(10281/25000:ℚ),(9977/100000:ℚ)],![(4743/50000:ℚ),(4743/50000:ℚ),(10369/20000:ℚ)],![(13851/100000:ℚ),(13213/100000:ℚ),(663/5000:ℚ)]]

private def path43 : Fin 2 → TransverseBlockModel := ![path43_0,path43_1]

private def cell43 : TransverseTaylorCell 2 where
  path := path43
  rounded := ![![25152802345,12220618890,8553991450,7275142235,8505866921,282980975,2534009959],![12220618890,26029812430,4192762000,-1261560602,6129472279,1990209650,-3888485125],![8553991450,4192762000,22311845658,803934723,11038099680,11913857956,22982512143],![7275142235,-1261560602,803934723,31985009674,17209812295,24951799156,28308168048],![8505866921,6129472279,11038099680,17209812295,35803709517,6658510698,35778126374],![282980975,1990209650,11913857956,24951799156,6658510698,36867311162,29622204102],![2534009959,-3888485125,22982512143,28308168048,35778126374,29622204102,56784372454]]

private theorem cell43_valid : (cell43).ShiftValid P K 2282194667 := by
  refine TransverseTaylorCell.shiftValid_of_upper_rounding ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

private def spatial43 : Fin 3 → Fin 3 → RatInterval := ![![⟨(-69/100:ℚ),(-49/80:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(-241/400:ℚ),(-21/40:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(-241/400:ℚ),(-21/40:ℚ)⟩]]

private theorem spatial43_matches : ∀ a b, spatial43 a b =
    transverseDiagMeanContractBox (transverseMeanContractBox (seedBox 43) M) D a b := by
  decide +kernel

private theorem cell43_path_matches : ∀ (j : Fin 2) (r : Fin 7) (l : Fin 3),
    ((cell43).path j).bounds r l =
      transverseCoupledDiagonalPathBlocks spatial43 D M (transverseMeshInterval j) r l := by
  decide +kernel

theorem seed43_slack : SeedSlack 43 := by
  intro p k hp hk Y hY hM hD hBox
  have hp₂ : 2<p := (by norm_num [P] : (2:ℝ)<P.lo).trans_le hp.1
  have hLeaf (a b : Fin 3) : (spatial43 a b).Contains (Y a b) := by
    rw [spatial43_matches]
    exact transverseDiagMeanContractBox_contains (transverseMeanContractBox_contains hY hM) hD a b
  apply TransverseTaylorCell.sound_shifted (c:=cell43) (P:=P) (K:=K)
    (by norm_num) cell43_valid hp hk hp₂ (by norm_num) (by norm_num) (by norm_num) hBox
  · exact (seamTransverseSquares_le_box hBox).trans (by norm_num : _≤((12339/160000:ℚ):ℝ))
  · norm_num [P,budget,transverseScale]
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro j t ht r l
    rw [cell43_path_matches]
    have ht' : (transverseMeshInterval j).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(j.val:ℝ)/((2:ℕ):ℝ) := by positivity
    have right : ((j.val+1:ℕ):ℝ)/((2:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt j.isLt)
    exact transverseCoupledDiagonalPathBlocks_contains hLeaf hM hD ht'
      (left.trans ht.1) (ht.2.trans right) r l


theorem seed44_slack : SeedSlack 44 := by
  intro p k hp hk Y hY hM hD hBox
  exact ((by decide +kernel : ¬transverseDiagMeanBoxAdmissible (seedBox 44) D)
    (transverseDiagMeanBoxAdmissible_of_contains hY hD)).elim

end HlawkaSchatten.MiddlePrimal.HlawkaSeam330Band3Slice0
end
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MiddlePrimal
open HlawkaSchatten.MiddlePrimal.HlawkaSeam330Band3Slice0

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

theorem solution (r : Fin 21) (p k : ℝ) (Y : Fin 3 → Fin 3 → ℝ) :
    ((69/20:ℚ):ℝ)≤p → p≤((7/2:ℚ):ℝ) → ((784/625:ℚ):ℝ)≤k → k≤((637/500:ℚ):ℝ) →
    (∀ i j, if i=j then -((7/10:ℚ):ℝ)≤Y i j ∧ Y i j≤-((21/40:ℚ):ℝ)
      else ((18/25:ℚ):ℝ)≤Y i j ∧ Y i j≤((91/100:ℚ):ℝ)) → (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6=((41/50:ℚ):ℝ) →
    (((-29/50:ℚ):ℝ)≤(Y 0 0+Y 1 1+Y 2 2)/3 ∧ (Y 0 0+Y 1 1+Y 2 2)/3≤((-21/40:ℚ):ℝ)) →
    (∀ (i j : Fin 3),
      let lo : ℚ := if i=j then -(7/10:ℚ) else (18/25:ℚ)
      let hi : ℚ := if i=j then -(21/40:ℚ) else (91/100:ℚ)
      let mid := (lo+hi)/2
      if ((132049526733567812426377472171563015243524647543494953508 >>> (9*r.val)) % 512:ℕ).testBit (8-(i.val*3+j.val))
        then (mid:ℝ)≤Y i j ∧ Y i j≤(hi:ℝ)
        else (lo:ℝ)≤Y i j ∧ Y i j≤(mid:ℝ)) →
    tripleDeficit p k (fun i j => if j=i then (Y 0 0+Y 1 1+Y 2 2)/3 else (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6)-((11/2000:ℚ):ℝ)≤tripleDeficit p k Y := by
  intro hp0 hp1 hk0 hk1 hb hm hd hSeed
  have hp : P.Contains p := ⟨hp0,hp1⟩
  have hk : K.Contains k := ⟨hk0,hk1⟩
  have hmean : M.Contains (averageOffDiagonal Y) := ⟨le_of_eq hm.symm,le_of_eq hm⟩
  rw [←seamPublicOrbit Y]
  fin_cases r
  · have hs : ∀ a b,(seedBox 24 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 24) Y).mp hSeed
    exact seed24_slack hp hk hs hmean hd hb
  · have hs : ∀ a b,(seedBox 25 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 25) Y).mp hSeed
    exact seed25_slack hp hk hs hmean hd hb
  · have hs : ∀ a b,(seedBox 26 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 26) Y).mp hSeed
    exact seed26_slack hp hk hs hmean hd hb
  · have hs : ∀ a b,(seedBox 27 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 27) Y).mp hSeed
    exact seed27_slack hp hk hs hmean hd hb
  · have hs : ∀ a b,(seedBox 28 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 28) Y).mp hSeed
    exact seed28_slack hp hk hs hmean hd hb
  · have hs : ∀ a b,(seedBox 29 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 29) Y).mp hSeed
    exact seed29_slack hp hk hs hmean hd hb
  · have hs : ∀ a b,(seedBox 30 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 30) Y).mp hSeed
    exact seed30_slack hp hk hs hmean hd hb
  · have hs : ∀ a b,(seedBox 31 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 31) Y).mp hSeed
    exact seed31_slack hp hk hs hmean hd hb
  · have hs : ∀ a b,(seedBox 32 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 32) Y).mp hSeed
    exact seed32_slack hp hk hs hmean hd hb
  · have hs : ∀ a b,(seedBox 33 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 33) Y).mp hSeed
    exact seed33_slack hp hk hs hmean hd hb
  · have hs : ∀ a b,(seedBox 34 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 34) Y).mp hSeed
    exact seed34_slack hp hk hs hmean hd hb
  · have hs : ∀ a b,(seedBox 35 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 35) Y).mp hSeed
    exact seed35_slack hp hk hs hmean hd hb
  · have hs : ∀ a b,(seedBox 36 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 36) Y).mp hSeed
    exact seed36_slack hp hk hs hmean hd hb
  · have hs : ∀ a b,(seedBox 37 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 37) Y).mp hSeed
    exact seed37_slack hp hk hs hmean hd hb
  · have hs : ∀ a b,(seedBox 38 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 38) Y).mp hSeed
    exact seed38_slack hp hk hs hmean hd hb
  · have hs : ∀ a b,(seedBox 39 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 39) Y).mp hSeed
    exact seed39_slack hp hk hs hmean hd hb
  · have hs : ∀ a b,(seedBox 40 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 40) Y).mp hSeed
    exact seed40_slack hp hk hs hmean hd hb
  · have hs : ∀ a b,(seedBox 41 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 41) Y).mp hSeed
    exact seed41_slack hp hk hs hmean hd hb
  · have hs : ∀ a b,(seedBox 42 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 42) Y).mp hSeed
    exact seed42_slack hp hk hs hmean hd hb
  · have hs : ∀ a b,(seedBox 43 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 43) Y).mp hSeed
    exact seed43_slack hp hk hs hmean hd hb
  · have hs : ∀ a b,(seedBox 44 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 44) Y).mp hSeed
    exact seed44_slack hp hk hs hmean hd hb

#print axioms solution

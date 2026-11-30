-- Prove2me | solution 1 for V7.Stage4AboveTwoDualPhase.dualResidual_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:56:38.803086+00:00
-- url     : https://prove2.me/submissions/0099a285-7d14-42dd-82d8-5a4fbc886172

import Definitions.hex_43.hex_ed.Def_V7_Proofs_Stage4AboveTwoPrimalRepair_Closure
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Definitions.hex_ce.hex_16.Def_V7_Proofs_Stage4AboveTwoDualPhase_DualEnergy
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_30.hex_e2.Thm_O3_Stage2RouteD_pairing_add_right
import Theorems.hex_b9.hex_6c.Thm_O3_Stage2RouteD_pairing_smul_left
import Theorems.hex_36.hex_3a.Thm_O3_Stage2RouteD_pairing_smul_right
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_1d.hex_95.Thm_V7_Stage4AboveTwoIdentity_alpha_weighted_primal
import Theorems.hex_21.hex_6c.Thm_V7_Stage4AboveTwo_aboveMixedResidual_lower
import Theorems.hex_5c.hex_14.Thm_V7_abovePointwiseResidualIdentity
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right


section
set_option autoImplicit true
open scoped BigOperators
namespace V7.Stage4AboveTwoDualPhase
private lemma coefficient_u_pos (n : ℕ) (hn : 1 ≤ n) (u dw : ScalarSeq)
    (alpha c b : ScalarMatrix)
    (hcoeff : AboveCoefficientAssumptions n u dw alpha c b) :
    ∀ i ≤ n, 0 < u i := by
  rcases hcoeff with
    ⟨hu0, hun, hdwn, hc00, hb00, hweights, hcstep, hrows, hsupp, hbrows⟩
  intro i hi
  by_cases hi0 : i = 0
  · simpa [hi0] using hu0
  by_cases hin : i < n
  · exact (hweights i hin).1
  · have hieq : i = n := by omega
    rw [hieq, hun]
    exact (hweights (n - 1) (by omega)).1
private lemma coefficient_dw_nonneg (n : ℕ) (hn : 1 ≤ n)
    (u dw : ScalarSeq) (alpha c b : ScalarMatrix)
    (hcoeff : AboveCoefficientAssumptions n u dw alpha c b) :
    ∀ k < n, 0 ≤ dw k := by
  rcases hcoeff with
    ⟨hu0, hun, hdwn, hc00, hb00, hweights, hcstep, hrows, hsupp, hbrows⟩
  intro k hk
  rw [(hweights k hk).2.2.1]
  by_cases hk0 : k = 0
  · simp [hk0, hu0.le]
  · simp only [hk0, ↓reduceIte]
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hmono := (hweights (k - 1) (by omega)).2.1
    simpa [Nat.sub_add_cancel hk1] using sub_nonneg.mpr hmono
private lemma coefficient_X_representation (n : ℕ) (u dw : ScalarSeq)
    (alpha c b : ScalarMatrix)
    (hcoeff : AboveCoefficientAssumptions n u dw alpha c b)
    (B X : VectorSeq d) (hX : BelowXRecurrence n b B X) :
    ∀ k ≤ n, X k = weightedSum (k + 1) (c k) B := by
  rcases hcoeff with
    ⟨hu0, hun, hdwn, hc00, hb00, hweights, hcstep, hrows, hsupp, hbrows⟩
  intro k hk
  induction k with
  | zero =>
    rw [hX.1]
    ext j
    simp [weightedSum, hc00]
  | succ k ih =>
    have hkn : k < n := by omega
    rw [hX.2 k hkn, ih (by omega)]
    ext j
    simp only [weightedSum, Pi.sub_apply]
    have hsupport := hsupp k (by omega) (k + 1) (by omega)
    have hold : (∑ i ∈ Finset.range (k + 1), c k i * B i j) =
        ∑ i ∈ Finset.range (k + 2), c k i * B i j := by
      rw [Finset.sum_range_succ (fun i ↦ c k i * B i j) (k + 1),
        hsupport, zero_mul, add_zero]
    rw [hold]
    apply Eq.symm
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hb := (hcstep k hkn i).2
    rw [hb]
    ring
private lemma coefficient_X_weighted_step (n : ℕ) (hn : 1 ≤ n)
    (u dw : ScalarSeq) (alpha c b : ScalarMatrix)
    (hcoeff : AboveCoefficientAssumptions n u dw alpha c b)
    (B X : VectorSeq d) (hX : BelowXRecurrence n b B X) :
    ∀ k < n,
      u (k + 1) • X (k + 1) - u k • X k =
        dw (k + 1) • B (k + 1) + dw k • (B (k + 1) - B k) := by
  rcases hcoeff with
    ⟨hu0, hun, hdwn, hc00, hb00, hweights, hcstep, hrows, hsupp, hbrows⟩
  have hu_pos := coefficient_u_pos n hn u dw alpha c b
    ⟨hu0, hun, hdwn, hc00, hb00, hweights, hcstep, hrows, hsupp, hbrows⟩
  have hrep := coefficient_X_representation n u dw alpha c b
    ⟨hu0, hun, hdwn, hc00, hb00, hweights, hcstep, hrows, hsupp, hbrows⟩ B X hX
  intro k hk
  rw [hrep k (by omega), hrep (k + 1) (by omega)]
  have hu : u (k + 1) ≠ 0 := ne_of_gt (hu_pos (k + 1) (by omega))
  ext j
  simp only [weightedSum, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsupport := hsupp k (by omega) (k + 1) (by omega)
  have hold : (∑ i ∈ Finset.range (k + 1), c k i * B i j) =
      ∑ i ∈ Finset.range (k + 2), c k i * B i j := by
    rw [Finset.sum_range_succ (fun i ↦ c k i * B i j) (k + 1),
      hsupport, zero_mul, add_zero]
  rw [hold]
  have hc := hcstep k hk
  have hpoint : ∀ i ∈ Finset.range (k + 2),
      u (k + 1) * (c (k + 1) i * B i j) - u k * (c k i * B i j) =
      ((dw (k + 1) + dw k) * (if i = k + 1 then B i j else 0) -
        dw k * (if i = k then B i j else 0)) := by
    intro i hi
    have hci := (hc i).1
    field_simp [hu] at hci
    by_cases hi1 : i = k + 1 <;> by_cases hi0 : i = k
    · omega
    · subst i
      simp [hi0] at hci ⊢
      linear_combination (B (k + 1) j) * hci
    · subst i
      simp [hi1] at hci ⊢
      linear_combination (B k j) * hci
    · simp [hi1, hi0] at hci ⊢
      linear_combination (B i j) * hci
  have hsum := Finset.sum_congr rfl hpoint
  rw [Finset.sum_sub_distrib] at hsum
  have hrhs :
      (∑ i ∈ Finset.range (k + 2),
        ((dw (k + 1) + dw k) * (if i = k + 1 then B i j else 0) -
          dw k * (if i = k then B i j else 0))) =
      (dw (k + 1) + dw k) * B (k + 1) j - dw k * B k j := by
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single (k + 1)]
      · simp
      · intro i hi hne; simp [hne]
      · simp
    · rw [Finset.sum_eq_single k]
      · simp
      · intro i hi hne; simp [hne]
      · simp
  rw [hrhs] at hsum
  have hsize : k + 1 + 1 = k + 2 := by omega
  rw [hsize, Finset.mul_sum, Finset.mul_sum, hsum]
  ring
private lemma pairing_add_right (x y z : Point d) :
    O3.pairing x (y + z) = O3.pairing x y + O3.pairing x z := by
  simp [O3.pairing, Finset.sum_add_distrib, mul_add]
private lemma pairing_sub_left (x y z : Point d) :
    O3.pairing (x - y) z = O3.pairing x z - O3.pairing y z := by
  simp [O3.pairing, Finset.sum_sub_distrib, sub_mul]
private lemma pairing_sub_right (x y z : Point d) :
    O3.pairing x (y - z) = O3.pairing x y - O3.pairing x z := by
  simp [O3.pairing, Finset.sum_sub_distrib, mul_sub]
private lemma pairing_smul_left (r : ℝ) (x y : Point d) :
    O3.pairing (r • x) y = r * O3.pairing x y :=
  O3.Stage2RouteD.pairing_smul_left r x y
private lemma pairing_smul_right (r : ℝ) (x y : Point d) :
    O3.pairing x (r • y) = r * O3.pairing x y :=
  O3.Stage2RouteD.pairing_smul_right r x y
private lemma sum_pairing_by_parts (n : ℕ) (u : ScalarSeq)
    (A X : VectorSeq d) :
    (∑ k ∈ Finset.range (n + 1),
        u k * O3.pairing (A k - A (k + 1)) (X k)) =
      u 0 * O3.pairing (A 0) (X 0) +
        (∑ k ∈ Finset.range n,
          O3.pairing (A (k + 1))
            (u (k + 1) • X (k + 1) - u k • X k)) -
        u n * O3.pairing (A (n + 1)) (X n) := by
  induction n with
  | zero => simp [pairing_sub_left]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    rw [pairing_sub_left, pairing_sub_right, pairing_smul_right,
      pairing_smul_right]
    ring
private lemma shifted_dw_pairing (n : ℕ) (dw : ScalarSeq)
    (A B : VectorSeq d) (hdwn : dw n = 0) :
    (∑ k ∈ Finset.range n,
      dw (k + 1) * O3.pairing (A (k + 1)) (B (k + 1))) =
    (∑ k ∈ Finset.range n, dw k * O3.pairing (A k) (B k)) -
      dw 0 * O3.pairing (A 0) (B 0) := by
  let f : ℕ → ℝ := fun k ↦ dw k * O3.pairing (A k) (B k)
  have hshift := Finset.sum_range_succ' f n
  have hend : f n = 0 := by simp [f, hdwn]
  rw [Finset.sum_range_succ, hend, add_zero] at hshift
  dsimp [f] at hshift ⊢
  linarith
private lemma free_bilinear_reduction (n : ℕ) (hn : 1 ≤ n)
    (u dw : ScalarSeq) (alpha c b : ScalarMatrix)
    (hcoeff : AboveCoefficientAssumptions n u dw alpha c b)
    (A B X : VectorSeq d) (hAn : A (n + 1) = 0)
    (hX : BelowXRecurrence n b B X) :
    (∑ k ∈ Finset.range n,
        O3.pairing (weightedSum (k + 1) (alpha (k + 1)) A) (B (k + 1))) -
      (∑ k ∈ Finset.range (n + 1),
        u k * O3.pairing (A k - A (k + 1)) (X k)) =
    ∑ k ∈ Finset.range n,
      dw k * O3.pairing (A k - A (k + 1)) (B (k + 1) - B k) := by
  rcases hcoeff with
    ⟨hu0, hun, hdwn, hc00, hb00, hweights, hcstep, hrows, hsupp, hbrows⟩
  let hcoeff' : AboveCoefficientAssumptions n u dw alpha c b :=
    ⟨hu0, hun, hdwn, hc00, hb00, hweights, hcstep, hrows, hsupp, hbrows⟩
  have hxstep := coefficient_X_weighted_step n hn u dw alpha c b hcoeff' B X hX
  have hparts := sum_pairing_by_parts n u A X
  have hlast : u n * O3.pairing (A (n + 1)) (X n) = 0 := by
    rw [hAn]
    simp [O3.pairing]
  rw [hlast, sub_zero] at hparts
  have hu0dw : u 0 = dw 0 := by
    have hd0 := (hweights 0 (by omega)).2.2.1
    simpa using hd0.symm
  have halpha :
      (∑ k ∈ Finset.range n,
        O3.pairing (weightedSum (k + 1) (alpha (k + 1)) A) (B (k + 1))) =
      ∑ k ∈ Finset.range n,
        dw k * O3.pairing (A k) (B (k + 1)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkn := Finset.mem_range.mp hk
    rw [Stage4AboveTwoIdentity.alpha_weighted_primal
      n u dw alpha c b hcoeff' A k hkn, pairing_smul_left]
  have hstep_sum :
      (∑ k ∈ Finset.range n,
        O3.pairing (A (k + 1))
          (u (k + 1) • X (k + 1) - u k • X k)) =
      (∑ k ∈ Finset.range n,
        dw (k + 1) * O3.pairing (A (k + 1)) (B (k + 1))) +
      ∑ k ∈ Finset.range n,
        dw k * (O3.pairing (A (k + 1)) (B (k + 1)) -
          O3.pairing (A (k + 1)) (B k)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn := Finset.mem_range.mp hk
    rw [hxstep k hkn, pairing_add_right, pairing_smul_right,
      pairing_smul_right, pairing_sub_right]
  have hshift := shifted_dw_pairing n dw A B hdwn
  rw [halpha, hparts, hstep_sum, hshift, hu0dw, hX.1]
  have hrhs :
      (∑ k ∈ Finset.range n,
        dw k * O3.pairing (A k - A (k + 1)) (B (k + 1) - B k)) =
      ((∑ k ∈ Finset.range n,
          dw k * O3.pairing (A k) (B (k + 1))) -
        (∑ k ∈ Finset.range n,
          dw k * O3.pairing (A k) (B k))) -
        (∑ k ∈ Finset.range n,
          dw k * (O3.pairing (A (k + 1)) (B (k + 1)) -
            O3.pairing (A (k + 1)) (B k))) := by
    simp_rw [pairing_sub_left, pairing_sub_right]
    repeat' rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [hrhs]
  ring
private lemma freeX_recurrence (n : ℕ) (b : ScalarMatrix) (B : VectorSeq d) :
    BelowXRecurrence n b B (freeX b B) := by
  constructor
  · rfl
  · intro k hk
    rfl
private lemma omega_even (p : ℝ) (x : Point d) :
    aboveUniformConstant p * lpNorm p (-x) ^ p =
      aboveUniformConstant p * lpNorm p x ^ p := by
  rw [show lpNorm p (-x) = lpNorm p x by
    change O3.lpNorm p (-x) = O3.lpNorm p x
    exact O3.lpNorm_neg p x]
private lemma primal_residual_eq_mixed (p : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (u dw : ScalarSeq) (alpha c b : ScalarMatrix)
    (hcoeff : AboveCoefficientAssumptions n u dw alpha c b)
    (A B X : VectorSeq d) (hAn : A (n + 1) = 0)
    (hX : BelowXRecurrence n b B X) :
    AbovePrimalResidual p n u alpha A B X
        (fun y ↦ aboveUniformConstant p * lpNorm p y ^ p) =
      Stage4AboveTwo.aboveMixedResidual p n u dw A (fun k ↦ -B k) := by
  have hbil := free_bilinear_reduction n hn u dw alpha c b hcoeff A B X hAn hX
  unfold AbovePrimalResidual BelowPrimalResidual Stage4AboveTwo.aboveMixedResidual
  rw [show ∀ a b c e : ℝ, (a + b + c) - e = a + b + (c - e) by
    intro a b c e; ring]
  rw [hbil]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hneg : -B k - -B (k + 1) = B (k + 1) - B k := by abel
  rw [hneg]
  have hnorm : lpNorm p (B k - B (k + 1)) =
      lpNorm p (B (k + 1) - B k) := by
    rw [show B k - B (k + 1) = -(B (k + 1) - B k) by abel]
    change O3.lpNorm p (-_) = O3.lpNorm p _
    rw [O3.lpNorm_neg]
  change
    u k / 2 * lpNorm (conjugateExponent p) (A k - A (k + 1)) ^ (2 : ℕ) +
        aboveUniformConstant p * lpNorm p (B k - B (k + 1)) ^ p +
        dw k * pairing (A k - A (k + 1)) (B (k + 1) - B k) = _
  rw [hnorm]
end V7.Stage4AboveTwoDualPhase
namespace V7
end V7
end

set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage4AboveTwoDualPhase
namespace V7.Stage4AboveTwoDualPhase
theorem _root_.solution (p : ℝ) (hp : 2 < p)
    (n : ℕ) (hn : 1 ≤ n) (u dw : ScalarSeq)
    (alpha c b : ScalarMatrix)
    (hcoeff : AboveCoefficientAssumptions n u dw alpha c b)
    (C D : VectorSeq d) :
    AboveDualResidual p n u alpha b C D
        (fun y ↦ aboveUniformConstant p * lpNorm p y ^ p) ≥
      -aboveErrorSum p n u dw := by
  have hid := V7.abovePointwiseResidualIdentity p hp d n hn
    u dw alpha c b (fun y ↦ aboveUniformConstant p * lpNorm p y ^ p)
    hcoeff (omega_even p)
  obtain ⟨A, B, hmap⟩ := hid.2.1 C D
  let A' : VectorSeq d := fun i ↦ if i ≤ n then A i else 0
  have hmap' : BelowResidualMap n u A' B C D := by
    refine ⟨?_, ?_, hmap.2.2⟩
    · dsimp [A']
      rw [if_pos le_rfl]
      exact hmap.1
    · intro i hi
      dsimp [A']
      rw [if_pos (by omega), if_pos (by omega)]
      exact hmap.2.1 i hi
  have hAn : A' (n + 1) = 0 := by simp [A']
  have hX := freeX_recurrence n b B
  have heq := hid.2.2.2.2 A' B C D (freeX b B) hAn hX hmap'
  have hprimal := primal_residual_eq_mixed
    p n hn u dw alpha c b hcoeff A' B (freeX b B) hAn hX
  have hmix := Stage4AboveTwo.aboveMixedResidual_lower p hp n u dw
    A' (fun k ↦ -B k)
    (fun k hk ↦ coefficient_u_pos n hn u dw alpha c b hcoeff k (by omega))
    (coefficient_dw_nonneg n hn u dw alpha c b hcoeff)
  rw [← heq, hprimal]
  exact hmix
end V7.Stage4AboveTwoDualPhase

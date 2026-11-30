-- Prove2me | solution 1 for V7.Stage4AboveTwoDualPhase.terminal_row
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:53:39.815702+00:00
-- url     : https://prove2.me/submissions/0c54439b-e738-421a-8479-f2decc64cb0c

import Definitions.hex_43.hex_ed.Def_V7_Proofs_Stage4AboveTwoPrimalRepair_Closure
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Definitions.hex_ce.hex_16.Def_V7_Proofs_Stage4AboveTwoDualPhase_DualEnergy
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_3c.hex_9e.Thm_V7_Stage4AboveTwoIdentity_triangle_sum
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
private lemma weightedSum_eq_sum_smul (m : ℕ) (a : ScalarSeq)
    (X : VectorSeq d) :
    weightedSum m a X = ∑ i ∈ Finset.range m, a i • X i := by
  ext j
  simp [weightedSum]
end V7.Stage4AboveTwoDualPhase
namespace V7
end V7
end

set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage4AboveTwoDualPhase
namespace V7.Stage4AboveTwoDualPhase
theorem _root_.solution (n : ℕ) (hn : 1 ≤ n)
    (u dw : ScalarSeq) (alpha c b : ScalarMatrix)
    (hcoeff : AboveCoefficientAssumptions n u dw alpha c b)
    (G r : VectorSeq d)
    (hr0 : r 0 = -(b n n) • G 0)
    (hr : ∀ k < n,
      r (k + 1) = r k -
        weightedSum (k + 2) (fun i ↦ b (n - i) (n - 1 - k)) G) :
    r n = G n := by
  rcases hcoeff with
    ⟨hu0, hun, hdwn, hc00, hb00, hweights, hcstep, hrows, hsupp, hbrows⟩
  let T : ℕ → Point d := fun s ↦
    weightedSum (s + 1) (fun i ↦ b (n - i) (n - s)) G
  have hunroll : ∀ k ≤ n,
      r k = -(∑ s ∈ Finset.range (k + 1), T s) := by
    intro k hk
    induction k with
    | zero =>
      rw [hr0]
      have hzero : weightedSum 1 (fun i ↦ b (n - i) n) G =
          b n n • G 0 := by
        ext j
        simp [weightedSum]
      have hsum0 : (∑ s ∈ Finset.range (0 + 1), T s) = T 0 := by simp
      rw [hsum0]
      dsimp [T]
      rw [hzero, neg_smul]
    | succ k ih =>
      have hkn : k < n := by omega
      rw [hr k hkn, ih (by omega)]
      have hidx : n - 1 - k = n - (k + 1) := by omega
      rw [hidx]
      change -(∑ s ∈ Finset.range (k + 1), T s) - T (k + 1) =
        -(∑ s ∈ Finset.range (k + 2), T s)
      rw [Finset.sum_range_succ T (k + 1)]
      abel
  have hT : (∑ s ∈ Finset.range (n + 1), T s) = -(G n) := by
    calc
      (∑ s ∈ Finset.range (n + 1), T s) =
          ∑ s ∈ Finset.range (n + 1),
            ∑ i ∈ Finset.range (s + 1), b (n - i) (n - s) • G i := by
        apply Finset.sum_congr rfl
        intro s hs
        exact weightedSum_eq_sum_smul _ _ _
      _ = ∑ j ∈ Finset.range (n + 1),
          ∑ l ∈ Finset.range (n - j + 1),
            b (j + l) j • G (n - (j + l)) := by
        rw [← Finset.sum_range_reflect
          (fun s ↦ ∑ i ∈ Finset.range (s + 1),
            b (n - i) (n - s) • G i) (n + 1)]
        apply Finset.sum_congr rfl
        intro j hj
        have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
        have hout : n + 1 - 1 - j = n - j := by omega
        rw [hout]
        have hcol : n - (n - j) = j := by omega
        rw [hcol]
        have href := Finset.sum_range_reflect
          (fun i ↦ b (n - i) j • G i) (n - j + 1)
        rw [← href]
        apply Finset.sum_congr rfl
        intro l hl
        have hln : l < n - j + 1 := Finset.mem_range.mp hl
        have hbidx : n - (n - j + 1 - 1 - l) = j + l := by omega
        have hGidx : n - j + 1 - 1 - l = n - (j + l) := by omega
        rw [hbidx, hGidx]
      _ = ∑ row ∈ Finset.range (n + 1),
          ∑ j ∈ Finset.range (row + 1), b row j • G (n - row) := by
        exact Stage4AboveTwoIdentity.triangle_sum
          (fun row j ↦ b row j • G (n - row)) n
      _ = -(G n) := by
        rw [Finset.sum_eq_single 0]
        · simp [hb00]
        · intro row hrow hrow0
          have hrowlt : row < n + 1 := Finset.mem_range.mp hrow
          have hrs := hbrows (row - 1) (by omega)
          have hrowsize : row - 1 + 2 = row + 1 := by omega
          rw [hrowsize] at hrs
          have hroweq : row - 1 + 1 = row := by omega
          rw [hroweq] at hrs
          rw [← Finset.sum_smul, hrs, zero_smul]
        · simp
  rw [hunroll n le_rfl, hT]
  simp
end V7.Stage4AboveTwoDualPhase

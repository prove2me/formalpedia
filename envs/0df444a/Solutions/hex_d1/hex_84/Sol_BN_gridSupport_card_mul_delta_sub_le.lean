-- Prove2me | solution 1 for BN.gridSupport_card_mul_delta_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:47:48.934463+00:00
-- url     : https://prove2.me/submissions/5e1fb7fb-b9b9-4fbe-9248-1c29bae7a83a

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Theorems.hex_0f.hex_27.Thm_BN_gridXMin_lt_a
import Theorems.hex_b4.hex_d9.Thm_BN_gridXMax_gt_t
import Theorems.hex_1c.hex_6f.Thm_BN_gridDelta_nonneg
import Theorems.hex_83.hex_22.Thm_BN_gridPt_strictMono
import Theorems.hex_2d.hex_50.Thm_BN_gridPt_zero
import Theorems.hex_98.hex_94.Thm_BN_gridPt_last
import Theorems.hex_36.hex_4c.Thm_BN_gridSupport_interval
import Theorems.hex_65.hex_66.Thm_BN_gridPt_succ
import Theorems.hex_80.hex_28.Thm_BN_gridPt_sub_eq
import Theorems.hex_86.hex_23.Thm_BN_not_mem_gridSupport_zero
import Theorems.hex_e3.hex_33.Thm_BN_not_mem_gridSupport_last
import Theorems.hex_75.hex_5e.Thm_BN_mem_gridSupport_iff
import Theorems.hex_ab.hex_8c.Thm_BN_IsTotallyNonneg_apply


set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
open Finset Filter Metric
noncomputable section
namespace BN
theorem _root_.solution {r c : ℕ} (hr : 0 < r)
    (a : Fin r → ℝ) (t : Fin c → ℝ) {N : ℕ} (hN : 0 < N)
    (i : Fin r) (j : Fin c) :
    |((gridSupport hr a t N i j).card : ℝ) * gridDelta hr a t N -
        max (t j - a i) 0| ≤ 2 * gridDelta hr a t N := by
  set S := gridSupport hr a t N i j
  set δ := gridDelta hr a t N
  set L := max (t j - a i) 0
  have h0nS : (0 : Fin (N + 1)) ∉ S := not_mem_gridSupport_zero hr a t N i j
  have hlastnS : Fin.last N ∉ S := not_mem_gridSupport_last hr a t hN i j
  by_cases hne : S.Nonempty
  · have hinter := gridSupport_interval hr a t hN i j hne
    set kmin := S.min' hne
    set ℓmax := S.max' hne
    have hkminS : kmin ∈ S := min'_mem S hne
    have hℓmaxS : ℓmax ∈ S := max'_mem S hne
    have hkmin0 : kmin ≠ 0 := fun h => h0nS (h ▸ hkminS)
    have hℓmaxN : ℓmax ≠ Fin.last N := fun h => hlastnS (h ▸ hℓmaxS)
    have hkminpos : 0 < kmin.val :=
      Nat.pos_of_ne_zero fun hv => hkmin0 (Fin.ext hv)
    have hℓmaxltFin : ℓmax < Fin.last N :=
      lt_of_le_of_ne (Fin.le_last ℓmax) hℓmaxN
    have hℓmaxlt : ℓmax.val < N := by
      simpa [Fin.lt_def, Fin.val_last] using hℓmaxltFin
    have hpred : kmin.val - 1 < N + 1 :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) kmin.isLt
    have hsucc : ℓmax.val + 1 < N + 1 := Nat.succ_lt_succ hℓmaxlt
    let kpred : Fin (N + 1) := ⟨kmin.val - 1, hpred⟩
    let ℓsucc : Fin (N + 1) := ⟨ℓmax.val + 1, hsucc⟩
    have hkpred_val : kpred.val = kmin.val - 1 := rfl
    have hℓsucc_val : ℓsucc.val = ℓmax.val + 1 := rfl
    have hkpred_lt : kpred < kmin := by
      refine Fin.lt_def.mpr ?_
      rw [hkpred_val]
      exact Nat.sub_lt hkminpos (by norm_num)
    have hℓsucc_gt : ℓmax < ℓsucc := by
      refine Fin.lt_def.mpr ?_
      rw [hℓsucc_val]
      exact Nat.lt_succ_self _
    have hkpred_nS : kpred ∉ S :=
      fun hk => (not_lt_of_ge (S.min'_le kpred hk)) hkpred_lt
    have hℓsucc_nS : ℓsucc ∉ S :=
      fun hk => (not_lt_of_ge (S.le_max' ℓsucc hk)) hℓsucc_gt
    have hxkmin : a i ≤ gridPt hr a t N kmin ∧ gridPt hr a t N kmin ≤ t j :=
      (mem_gridSupport_iff hr a t N i j kmin).mp hkminS
    have hxℓmax : a i ≤ gridPt hr a t N ℓmax ∧ gridPt hr a t N ℓmax ≤ t j :=
      (mem_gridSupport_iff hr a t N i j ℓmax).mp hℓmaxS
    have hxkpred : gridPt hr a t N kpred < a i := by
      have : ¬ (a i ≤ gridPt hr a t N kpred ∧ gridPt hr a t N kpred ≤ t j) := by
        rw [← mem_gridSupport_iff hr a t N i j kpred]
        simpa [S] using hkpred_nS
      rcases not_and_or.mp this with h | h
      · exact lt_of_not_ge h
      · have hlt : gridPt hr a t N kpred < gridPt hr a t N kmin :=
          gridPt_strictMono hr a t hN hkpred_lt
        linarith [hxkmin.1]
    have hxℓsucc : t j < gridPt hr a t N ℓsucc := by
      have : ¬ (a i ≤ gridPt hr a t N ℓsucc ∧ gridPt hr a t N ℓsucc ≤ t j) := by
        rw [← mem_gridSupport_iff hr a t N i j ℓsucc]
        simpa [S] using hℓsucc_nS
      rcases not_and_or.mp this with h | h
      · have hlt : gridPt hr a t N ℓmax < gridPt hr a t N ℓsucc :=
          gridPt_strictMono hr a t hN hℓsucc_gt
        linarith [hxℓmax.2]
      · exact lt_of_not_ge h
    have hle_kl : kmin ≤ ℓmax := S.min'_le ℓmax hℓmaxS
    have hdiff := gridPt_sub_eq hr a t N hle_kl
    have hcard : S.card = ℓmax.val + 1 - kmin.val := by
      rw [show S = Icc kmin ℓmax from hinter, Fin.card_Icc]
    have hcast_card : (ℓmax.val + 1 - kmin.val : ℕ) = ℓmax.val - kmin.val + 1 := by
      have : kmin.val ≤ ℓmax.val := Fin.val_le_of_le hle_kl
      omega
    have hmd : (S.card : ℝ) * δ =
        (gridPt hr a t N ℓmax - gridPt hr a t N kmin) + δ := by
      rw [hcard, hcast_card, Nat.cast_add, Nat.cast_one, add_mul, one_mul, hdiff]
    have hL : L = t j - a i :=
      max_eq_left (sub_nonneg.mpr (hxkmin.1.trans hxkmin.2))
    have hxkmin_eq : gridPt hr a t N kmin = gridPt hr a t N kpred + δ := by
      have hk : kpred.val + 1 < N + 1 := by
        have : kpred.val + 1 = kmin.val := by
          rw [hkpred_val]
          exact Nat.succ_pred_eq_of_pos hkminpos
        rw [this]
        exact kmin.isLt
      have heq : (⟨kpred.val + 1, hk⟩ : Fin (N + 1)) = kmin := by
        apply Fin.ext
        change kpred.val + 1 = kmin.val
        rw [hkpred_val]
        exact Nat.succ_pred_eq_of_pos hkminpos
      have hpt := gridPt_succ hr a t N kpred hk
      rw [heq] at hpt
      exact hpt
    have hxℓmax_eq : gridPt hr a t N ℓsucc = gridPt hr a t N ℓmax + δ :=
      gridPt_succ hr a t N ℓmax hsucc
    have hup : (S.card : ℝ) * δ - L ≤ δ := by
      rw [hmd, hL]
      nlinarith [hxℓmax.2, hxkmin.1]
    have hlow : L - (S.card : ℝ) * δ ≤ 2 * δ := by
      rw [hmd, hL]
      nlinarith [hxkpred, hxℓsucc, hxkmin_eq, hxℓmax_eq]
    rw [abs_le]
    constructor <;> linarith
  · have hm0 : S.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne)
    have hLnn : 0 ≤ L := le_max_right _ _
    rw [hm0, Nat.cast_zero, zero_mul, zero_sub, abs_neg, abs_of_nonneg hLnn]
    by_cases hta : t j ≤ a i
    · have hL : L = 0 := max_eq_right (sub_nonpos.mpr hta)
      rw [hL]
      exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (gridDelta_nonneg hr a t N)
    · have hlt : a i < t j := not_le.mp hta
      have hL : L = t j - a i := max_eq_left (le_of_lt (sub_pos.mpr hlt))
      let sL : Finset (Fin (N + 1)) :=
        univ.filter (fun k => gridPt hr a t N k < a i)
      have hsLne : sL.Nonempty := ⟨0, by
        simp [sL, mem_filter]
        rw [gridPt_zero]
        exact gridXMin_lt_a hr a t i⟩
      have hlastnL : Fin.last N ∉ sL := by
        intro h
        have : gridPt hr a t N (Fin.last N) < a i := (mem_filter.mp h).2
        rw [gridPt_last hr a t hN] at this
        exact (not_lt_of_ge (le_of_lt (hlt.trans (gridXMax_gt_t hr a t j)))) this
      set kstar := sL.max' hsLne
      have hkstar : gridPt hr a t N kstar < a i :=
        (mem_filter.mp (max'_mem sL hsLne)).2
      have hkstarN : kstar ≠ Fin.last N :=
        fun h => hlastnL (h ▸ max'_mem sL hsLne)
      have hkstarltFin : kstar < Fin.last N :=
        lt_of_le_of_ne (Fin.le_last kstar) hkstarN
      have hkstarlt : kstar.val < N := by
        simpa [Fin.lt_def, Fin.val_last] using hkstarltFin
      have hsucc : kstar.val + 1 < N + 1 := Nat.succ_lt_succ hkstarlt
      let knext : Fin (N + 1) := ⟨kstar.val + 1, hsucc⟩
      have hknext_gt : kstar < knext :=
        Fin.lt_def.mpr (by change kstar.val < knext.val; simp [knext])
      have hknext_nL : knext ∉ sL :=
        fun hk => (not_lt_of_ge (sL.le_max' knext hk)) hknext_gt
      have hai_le : a i ≤ gridPt hr a t N knext := by
        have : ¬ gridPt hr a t N knext < a i := by
          simpa [sL, mem_filter] using hknext_nL
        exact le_of_not_gt this
      have hknext_nS : knext ∉ S := fun hk => hne ⟨knext, hk⟩
      have htj_lt : t j < gridPt hr a t N knext := by
        have : ¬ (a i ≤ gridPt hr a t N knext ∧ gridPt hr a t N knext ≤ t j) := by
          rw [← mem_gridSupport_iff hr a t N i j knext]
          simpa [S] using hknext_nS
        rcases not_and_or.mp this with h | h
        · exact (h hai_le).elim
        · exact lt_of_not_ge h
      have hxeq : gridPt hr a t N knext = gridPt hr a t N kstar + δ :=
        gridPt_succ hr a t N kstar hsucc
      rw [hL]
      nlinarith [hkstar, htj_lt, hxeq, gridDelta_nonneg hr a t N]
end BN

-- Prove2me | solution 2 for RevenueOrdered.Tightness.tightRevenue_sorted
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:05:25.74315+00:00
-- url     : https://prove2.me/submissions/4c25c8f6-f5e4-481e-aea2-7adf6c52299c

import Mathlib
import Definitions.hex_5e.hex_ee.Def_RevenueOrdered_Tightness_ChoiceModel
import Definitions.hex_e4.hex_85.Def_RevenueOrdered_Tightness_RevenueOrdered
import Definitions.hex_95.hex_6d.Def_RevenueOrdered_Tightness_TightInstance
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
noncomputable section

open RevenueOrdered.Tightness in
theorem tbNum_be49 (k : ℕ) (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    numRevenues (tightRevenue k ε) = k := by
  have himg : revenueValues (tightRevenue k ε) =
      (Finset.Icc 1 k).image (fun j : ℕ => (ε ^ j)⁻¹) := by
    ext y
    simp only [revenueValues, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨x, rfl⟩
      have h1 := x.property
      have h2 := x.val.1.isLt
      exact ⟨x.val.2.val, ⟨h1.1, by omega⟩, rfl⟩
    · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
      exact ⟨⟨(⟨k, by omega⟩, ⟨j, by omega⟩), hj1, hj2⟩, rfl⟩
  unfold numRevenues
  rw [himg, Finset.card_image_of_injOn]
  · simp
  · intro a _ b _ hab
    have h : ε ^ a = ε ^ b := inv_injective hab
    exact pow_right_injective₀ hε (by linarith) h

open RevenueOrdered.Tightness

theorem solution (k : ℕ) (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    (∀ x : TightProduct k, 0 < tightRevenue k ε x) ∧
      ∃ h : numRevenues (tightRevenue k ε) = k,
        ∀ i : Fin k, sortedRevenue (tightRevenue k ε) (Fin.cast h.symm i) = (ε ^ (i.val + 1))⁻¹ := by
  classical
  have hc : numRevenues (tightRevenue k ε) = k := tbNum_be49 k ε hε hε2
  refine ⟨fun x => inv_pos.mpr (pow_pos hε _), hc, ?_⟩
  let f : Fin (numRevenues (tightRevenue k ε)) → ℝ := fun j => (ε ^ (j.val + 1))⁻¹
  have hm : ∀ j, f j ∈ revenueValues (tightRevenue k ε) := by
    intro j
    have hj : j.val + 1 ≤ k := by
      have hlt := j.isLt
      omega
    let x : TightProduct k := ⟨(⟨k, Nat.lt_succ_self k⟩,
      ⟨j.val + 1, Nat.lt_succ_of_le hj⟩), Nat.succ_le_succ (Nat.zero_le j.val), hj⟩
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  have hmono : StrictMono f := by
    intro a b hab
    apply (inv_lt_inv₀ (pow_pos hε _) (pow_pos hε _)).mpr
    apply pow_lt_pow_right_of_lt_one₀ hε (by linarith)
    exact Nat.succ_lt_succ hab
  have heq := Finset.orderEmbOfFin_unique (s := revenueValues (tightRevenue k ε)) rfl hm hmono
  intro i
  have h := congrFun heq (Fin.cast hc.symm i)
  exact h.symm

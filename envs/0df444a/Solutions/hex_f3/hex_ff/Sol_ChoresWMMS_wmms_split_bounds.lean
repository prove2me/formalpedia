-- Prove2me | solution 1 for ChoresWMMS.wmms_split_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:12:45.118524+00:00
-- url     : https://prove2.me/submissions/f342d349-1785-4e1b-8950-88c472074262

import Theorems.hex_7b.hex_20.Thm_ChoresWMMS_wmms_item_monotone

open ChoresWMMS Finset

theorem solution {N M M' : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] [Fintype M'] [DecidableEq M'] (I : ChoresWMMS.Instance N (M ⊕ M'))
    (hpos : ∀ j, 0 < I.w j) (i : N) (hnn : ∀ e, 0 ≤ I.v i e) :
    max (WMMS (⟨I.w, fun k e => I.v k (Sum.inl e)⟩ : ChoresWMMS.Instance N M) i)
        (WMMS (⟨I.w, fun k e => I.v k (Sum.inr e)⟩ : ChoresWMMS.Instance N M') i)
      ≤ WMMS I i ∧
    WMMS I i ≤ WMMS (⟨I.w, fun k e => I.v k (Sum.inl e)⟩ : ChoresWMMS.Instance N M) i +
        WMMS (⟨I.w, fun k e => I.v k (Sum.inr e)⟩ : ChoresWMMS.Instance N M') i := by
  set I1 : ChoresWMMS.Instance N M := ⟨I.w, fun k e => I.v k (Sum.inl e)⟩ with hI1
  set I2 : ChoresWMMS.Instance N M' := ⟨I.w, fun k e => I.v k (Sum.inr e)⟩ with hI2
  constructor
  · apply max_le
    · exact wmms_item_monotone I1 I Sum.inl Sum.inl_injective rfl hpos i (fun e => le_refl _) hnn
    · exact wmms_item_monotone I2 I Sum.inr Sum.inr_injective rfl hpos i (fun e => le_refl _) hnn
  · obtain ⟨B1, -, hB1⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := M → N))
      (fun A => unfairness I1 i A)
    obtain ⟨B2, -, hB2⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := M' → N))
      (fun A => unfairness I2 i A)
    set A : M ⊕ M' → N := Sum.elim B1 B2
    have hcost : ∀ j, I.cost i (bundle A j) = I1.cost i (bundle B1 j) + I2.cost i (bundle B2 j) := by
      intro j
      unfold Instance.cost bundle
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type]
      rfl
    have hU : unfairness I i A ≤ unfairness I1 i B1 + unfairness I2 i B2 := by
      unfold unfairness
      apply Finset.sup'_le; intro j _
      rw [hcost, add_div]
      exact add_le_add (Finset.le_sup' (fun j => I1.cost i (bundle B1 j) / I1.w j) (mem_univ j))
        (Finset.le_sup' (fun j => I2.cost i (bundle B2 j) / I2.w j) (mem_univ j))
    unfold WMMS
    rw [hB1, hB2]
    show I.w i * _ ≤ I.w i * _ + I.w i * _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (le_trans (Finset.inf'_le _ (mem_univ A)) hU) (hpos i).le

-- Prove2me | solution 1 for ChoresWMMS.agent_addition_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:04:43.907086+00:00
-- url     : https://prove2.me/submissions/cb2449bd-1dd0-4bd4-ba80-3ea25011a202

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open ChoresWMMS Finset

theorem solution {N N' M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype N']
    [DecidableEq N'] [Nonempty N'] [Fintype M] [DecidableEq M] (I : ChoresWMMS.Instance N M)
    (I' : ChoresWMMS.Instance N' M) (g : N → N') (hg : Function.Injective g)
    (hw : ∀ j, I'.w (g j) = I.w j) (hpos' : ∀ j', 0 < I'.w j') (i : N)
    (hv : ∀ e, I'.v (g i) e = I.v i e) (hnn : ∀ e, 0 ≤ I.v i e) :
    WMMS I' (g i) / I'.w (g i) ≤ WMMS I i / I.w i := by
  have hpos : ∀ j, 0 < I.w j := fun j => by rw [← hw]; exact hpos' _
  have hcost : ∀ S, I'.cost (g i) S = I.cost i S := by
    intro S; unfold Instance.cost; exact Finset.sum_congr rfl (fun e _ => hv e)
  have hb : ∀ (A : M → N) j, bundle (g ∘ A) (g j) = bundle A j := by
    intro A j; ext e; simp [bundle, hg.eq_iff]
  have hU : ∀ A : M → N, unfairness I' (g i) (g ∘ A) ≤ unfairness I i A := by
    intro A; unfold unfairness
    apply Finset.sup'_le; intro j' _
    by_cases hj : ∃ j, g j = j'
    · obtain ⟨j, rfl⟩ := hj
      rw [hb, hcost, hw]
      exact Finset.le_sup' (fun j => I.cost i (bundle A j) / I.w j) (mem_univ j)
    · have hempty : bundle (g ∘ A) j' = ∅ := by
        ext e; simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.comp, Finset.notMem_empty, iff_false]
        intro h; exact hj ⟨A e, h⟩
      rw [hempty]
      simp only [Instance.cost, Finset.sum_empty, zero_div]
      obtain ⟨j0⟩ := (inferInstance : Nonempty N)
      exact le_trans (div_nonneg (Finset.sum_nonneg (fun e _ => hnn e)) (hpos j0).le)
        (Finset.le_sup' (fun j => I.cost i (bundle A j) / I.w j) (mem_univ j0))
  have hr : WMMS I i / I.w i = univ.inf' univ_nonempty (fun A => unfairness I i A) := by
    unfold WMMS; have := hpos i; field_simp
  have hr' : WMMS I' (g i) / I'.w (g i) =
      univ.inf' univ_nonempty (fun A => unfairness I' (g i) A) := by
    unfold WMMS; have := hpos' (g i); field_simp
  rw [hr, hr']
  apply Finset.le_inf'; intro A _
  exact le_trans (Finset.inf'_le _ (mem_univ _)) (hU A)

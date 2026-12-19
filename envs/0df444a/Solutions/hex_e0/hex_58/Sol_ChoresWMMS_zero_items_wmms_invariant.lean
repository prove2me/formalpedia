-- Prove2me | solution 1 for ChoresWMMS.zero_items_wmms_invariant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:42:50.155245+00:00
-- url     : https://prove2.me/submissions/f3e12e15-c53f-4c44-a7c2-f31422c8c7a0

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open ChoresWMMS Finset

theorem solution {N M M' : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] [Fintype M'] [DecidableEq M'] (I : ChoresWMMS.Instance N M)
    (I' : ChoresWMMS.Instance N M') (f : M → M') (hf : Function.Injective f)
    (hw : I'.w = I.w) (i : N) (hv : ∀ e, I'.v i (f e) = I.v i e)
    (hz : ∀ e', e' ∉ Set.range f → I'.v i e' = 0) :
    WMMS I' i = WMMS I i := by
  have hcost : ∀ (A' : M' → N) (j : N), I'.cost i (bundle A' j) = I.cost i (bundle (A' ∘ f) j) := by
    intro A' j
    unfold Instance.cost bundle
    rw [Finset.sum_filter, Finset.sum_filter]
    symm
    apply Fintype.sum_of_injective f hf
    · intro e' he'; simp [hz e' he']
    · intro e; simp [hv]
  have hU : ∀ A' : M' → N, unfairness I' i A' = unfairness I i (A' ∘ f) := by
    intro A'; unfold unfairness; simp_rw [hcost, hw]
  obtain ⟨j0⟩ := (inferInstance : Nonempty N)
  unfold WMMS
  rw [hw]
  congr 1
  apply le_antisymm
  · apply Finset.le_inf'; intro A _
    have hext : (Function.extend f A (fun _ => j0)) ∘ f = A := by
      funext e; exact hf.extend_apply A _ e
    calc (univ : Finset (M' → N)).inf' univ_nonempty (fun A' => unfairness I' i A')
        ≤ unfairness I' i (Function.extend f A (fun _ => j0)) := Finset.inf'_le _ (mem_univ _)
      _ = unfairness I i A := by rw [hU, hext]
  · apply Finset.le_inf'; intro A' _
    rw [hU]
    exact Finset.inf'_le _ (mem_univ _)

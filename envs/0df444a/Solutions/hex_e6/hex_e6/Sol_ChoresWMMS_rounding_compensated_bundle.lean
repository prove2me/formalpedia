-- Prove2me | solution 1 for ChoresWMMS.rounding_compensated_bundle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:30:50.844174+00:00
-- url     : https://prove2.me/submissions/8a9e4293-9962-4867-87d8-8b56c4fe6584

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

open ChoresWMMS Finset

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : ChoresWMMS.Instance N M) (B : N → M → N) (qs : N → N → List ℕ)
    (hqs : IsRoundingCompensation I B qs) (i : N) (C : RoundedItems N M qs → N)
    (hC1 : ∀ e, C (Sum.inl e) = B i e)
    (hC2 : ∀ j (t : Fin (qs i j).length), C (Sum.inr ⟨(i, j), t⟩) = j) (j : N) :
    (roundValues I qs).cost i (bundle C j) =
      ∑ e ∈ bundle (B i) j, roundDownCost (wmax I) (I.v i e) +
        ((qs i j).map fun q => wmax I / (2 : ℝ) ^ q).sum ∧
    (roundValues I qs).cost i (bundle C j) = I.cost i (bundle (B i) j) := by
  have key : (roundValues I qs).cost i (bundle C j) =
      ∑ e ∈ bundle (B i) j, roundDownCost (wmax I) (I.v i e) +
        ((qs i j).map fun q => wmax I / (2 : ℝ) ^ q).sum := by
    unfold Instance.cost bundle
    rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sigma]
    have h1 : ∑ e : M, (if C (Sum.inl e) = j then (roundValues I qs).v i (Sum.inl e) else 0) =
        ∑ e ∈ univ.filter (fun e => B i e = j), roundDownCost (wmax I) (I.v i e) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hC1]; rfl
    rw [h1]
    congr 1
    rw [Finset.sum_eq_single (i, j)]
    · have : ∀ t : Fin (qs i j).length,
          (if C (Sum.inr ⟨(i, j), t⟩) = j then (roundValues I qs).v i (Sum.inr ⟨(i, j), t⟩)
            else 0) = wmax I / (2 : ℝ) ^ (qs i j)[(t : ℕ)] := by
        intro t
        rw [if_pos (hC2 j t)]
        simp [roundValues]
      rw [Finset.sum_congr rfl fun t _ => this t]
      exact Fin.sum_univ_fun_getElem (qs i j) (fun q => wmax I / (2 : ℝ) ^ q)
    · rintro ⟨i', j'⟩ _ hne
      apply Finset.sum_eq_zero
      intro t _
      split_ifs with hc
      · show (if i' = i then _ else (0:ℝ)) = 0
        split_ifs with hi
        · subst hi
          rw [hC2] at hc
          exact absurd (by rw [hc]) hne
        · rfl
      · rfl
    · simp
  refine ⟨key, ?_⟩
  rw [key, (hqs i j).2]
  unfold bundle
  ring

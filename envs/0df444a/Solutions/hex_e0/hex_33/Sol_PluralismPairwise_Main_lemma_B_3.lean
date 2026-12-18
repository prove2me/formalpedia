-- Prove2me | solution 1 for PluralismPairwise.Main.lemma_B_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:11:23.629723+00:00
-- url     : https://prove2.me/submissions/ccd17932-009f-4f4f-b2d2-7d423bace643

import Definitions.hex_2a.hex_a6.Def_PluralismPairwise_Main_Core

open PluralismPairwise.Main

theorem solution {X : Type*} [Fintype X] [DecidableEq X] {Y : X → Type*} [∀ x, Fintype (Y x)]
    {I : Type*} [Fintype I] (phi : RuleAggregator (Rule X Y)) (hperm : PermutationInvariant phi)
    (M : PriorityModel I (Rule X Y)) (hmodel : IsPriorityModel M) (hnorm : IsNormalized M)
    (j : I) (q : Query X Y)
    (hinsep : PerfectlyInseparableAt M j q) :
    phi (fun F => gap M j F q) = phi (fun F => gap M j F q.swap) := by
  classical
  obtain ⟨delta, _, A, ⟨e⟩, hA, hAc⟩ := hinsep
  -- the involution exchanging the two halves of the partition
  let sigma : Rule X Y ≃ Rule X Y :=
    ((Equiv.sumCompl (· ∈ A)).symm.trans
      ((Equiv.sumCongr e e.symm).trans (Equiv.sumComm _ _))).trans (Equiv.sumCompl (· ∈ A))
  have hsigma : ∀ F, gap M j (sigma F) q = -gap M j F q := by
    intro F
    by_cases hF : F ∈ A
    · have : sigma F = (e ⟨F, hF⟩).1 := by
        simp [sigma, Equiv.sumCompl_symm_apply_of_pos hF]
      rw [this, hA F hF, hAc _ (e ⟨F, hF⟩).2]
    · have : sigma F = (e.symm ⟨F, hF⟩).1 := by
        simp [sigma, Equiv.sumCompl_symm_apply_of_neg hF]
      rw [this, hAc F hF, hA _ (e.symm ⟨F, hF⟩).2, neg_neg]
  have hswap : (fun F => gap M j F q.swap) = (fun F => gap M j F q) ∘ sigma := by
    funext F
    simp only [Function.comp, hsigma]
    simp only [gap, Query.swap]
    ring
  rw [hswap, hperm]

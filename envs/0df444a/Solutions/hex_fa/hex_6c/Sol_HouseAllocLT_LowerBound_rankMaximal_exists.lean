-- Prove2me | solution 1 for HouseAllocLT.LowerBound.rankMaximal_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:57:10.175214+00:00
-- url     : https://prove2.me/submissions/68afb60c-34f2-4b57-a34f-df5d6c7cb816

import Definitions.hex_8f.hex_bc.Def_HouseAllocLT_LowerBound_RankMaximal

open scoped BigOperators
open Classical

namespace HouseAllocLT.LowerBound.AuxRME
open HouseAllocLT.LowerBound

noncomputable def S {n m : ℕ} (P : Profile n m) : ℕ → Finset (Assignment n m)
  | 0 => feasibleMatchings P
  | k + 1 => (S P k).filter (fun μ => ∀ ν ∈ S P k, rankCount P ν k ≤ rankCount P μ k)

lemma S_sub {n m : ℕ} (P : Profile n m) : ∀ k, S P k ⊆ feasibleMatchings P
  | 0 => le_rfl
  | k + 1 => fun μ hμ => S_sub P k (Finset.mem_filter.mp hμ).1

lemma S_nonempty {n m : ℕ} (P : Profile n m) : ∀ k, (S P k).Nonempty
  | 0 => TwoStageMatch.matchings_nonempty _ _ _
  | k + 1 => by
      obtain ⟨μ, hμ, hmax⟩ := Finset.exists_max_image (S P k) (fun ν => rankCount P ν k)
        (S_nonempty P k)
      exact ⟨μ, Finset.mem_filter.mpr ⟨hμ, hmax⟩⟩

lemma S_inv {n m : ℕ} (P : Profile n m) : ∀ k, ∀ μ ∈ S P k, ∀ ν ∈ feasibleMatchings P,
    (ν ∈ S P k ∧ ∀ j < k, rankCount P μ j = rankCount P ν j) ∨
    ∃ j < k, rankCount P ν j < rankCount P μ j ∧ ∀ i < j, rankCount P μ i = rankCount P ν i
  | 0 => fun μ _ ν hν => Or.inl ⟨hν, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | k + 1 => by
      intro μ hμ ν hν
      have hμ' := Finset.mem_filter.mp hμ
      rcases S_inv P k μ hμ'.1 ν hν with ⟨hνk, hagree⟩ | ⟨j, hj, hlt, hpre⟩
      · have hle := hμ'.2 ν hνk
        rcases hle.lt_or_eq with hlt | heq
        · exact Or.inr ⟨k, Nat.lt_succ_self k, hlt, hagree⟩
        · left
          refine ⟨Finset.mem_filter.mpr ⟨hνk, fun ν' hν' => heq ▸ hμ'.2 ν' hν'⟩, ?_⟩
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact hagree j hj
          · exact heq.symm
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hlt, hpre⟩

end HouseAllocLT.LowerBound.AuxRME

open HouseAllocLT.LowerBound HouseAllocLT.LowerBound.AuxRME in
theorem solution {n m : ℕ} (P : Profile n m) : ∃ μ, RankMaximal P μ := by
  obtain ⟨μ, hμ⟩ := S_nonempty P (rankLength P)
  have hfeas : ∀ ν, ν ∈ feasibleMatchings P ↔ Feasible P ν := by
    intro ν; simp [feasibleMatchings, TwoStageMatch.matchings, Feasible]
  refine ⟨μ, (hfeas μ).mp (S_sub P _ hμ), fun ν hν => ?_⟩
  rcases S_inv P (rankLength P) μ hμ ν ((hfeas ν).mpr hν) with ⟨-, h⟩ | h
  · exact Or.inl h
  · exact Or.inr h

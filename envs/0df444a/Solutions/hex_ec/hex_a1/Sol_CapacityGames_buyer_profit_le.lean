-- Prove2me | solution 1 for CapacityGames.buyer_profit_le
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:25:11.447257+00:00
-- url     : https://prove2.me/submissions/a983cf66-c3d9-4103-b5b4-b35006da76ef

import Mathlib
import Definitions.hex_67.hex_b3.Def_CapacityGames_SetFunction
import Definitions.hex_0e.hex_8b.Def_CapacityGames_Model

open MeasureTheory

namespace CapacityGames

theorem marg_antitone_aux {N : Type*} [DecidableEq N] (f : Finset N → ℝ)
    (hf : LocalSubmodular f) (T : Finset N) (j : N) (hj : j ∈ T) (D : Finset N)
    (hD : Disjoint T D) :
    f (T ∪ D) - f ((T ∪ D).erase j) ≤ f T - f (T.erase j) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert k D hk ih =>
    have hkT : k ∉ T := fun h => Finset.disjoint_left.mp hD h (Finset.mem_insert_self _ _)
    have hD' : Disjoint T D := hD.mono_right (Finset.subset_insert _ _)
    have hjk : j ≠ k := fun h => hkT (h ▸ hj)
    have hkTD : k ∉ T ∪ D := by simp [hkT, hk]
    have hS : T ∪ insert k D = insert k (T ∪ D) := by
      ext x; simp
    have h1 := hf (insert k (T ∪ D)) j (by simp [hj]) k (Finset.mem_insert_self _ _) hjk
    have e1 : (insert k (T ∪ D)).erase k = T ∪ D := Finset.erase_insert hkTD
    have e2 : ((insert k (T ∪ D)).erase j).erase k = (T ∪ D).erase j := by
      rw [Finset.erase_right_comm, e1]
    rw [e1, e2] at h1
    rw [hS]
    linarith [ih hD']

theorem lemma_1' {N : Type*} [Fintype N] [DecidableEq N] (f : Finset N → ℝ)
    (hf : LocalSubmodular f) (S : Finset N) :
    ∑ i ∈ Finset.univ \ S, (f Finset.univ - f (Finset.univ.erase i)) ≤
      f Finset.univ - f S := by
  have key : ∀ D : Finset N, Disjoint S D →
      ∑ i ∈ D, (f Finset.univ - f (Finset.univ.erase i)) ≤ f (S ∪ D) - f S := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro _; simp
    | @insert k D hk ih =>
      intro hD
      have hkS : k ∉ S := fun h => Finset.disjoint_left.mp hD h (Finset.mem_insert_self _ _)
      have hD' : Disjoint S D := hD.mono_right (Finset.subset_insert _ _)
      have hkSD : k ∉ S ∪ D := by simp [hkS, hk]
      have hS : S ∪ insert k D = insert k (S ∪ D) := by
        ext x; simp
      set T := insert k (S ∪ D)
      have hm := marg_antitone_aux f hf T k (Finset.mem_insert_self _ _) (Finset.univ \ T)
        Finset.disjoint_sdiff
      rw [Finset.union_sdiff_of_subset (Finset.subset_univ _),
        show T.erase k = S ∪ D from Finset.erase_insert hkSD] at hm
      rw [Finset.sum_insert hk, hS]
      linarith [ih hD']
  have := key (Finset.univ \ S) Finset.disjoint_sdiff
  rwa [Finset.union_sdiff_of_subset (Finset.subset_univ _)] at this

end CapacityGames

open CapacityGames in
theorem solution {N Ω : Type*} [Fintype N] [DecidableEq N] [MeasurableSpace Ω]
    (G : CapacityGame N Ω) (hG : G.IsValid)
    (hsub : LocalSubmodular (scOptValue G))
    (Δ : N → (N → ℝ) → ℝ) (hΔ : ∀ i, ∀ t ∈ G.capSet, 0 ≤ Δ i t) (hcons : Consistent G Δ)
    (p : Choice N Ω) (hp : BidFeasible G (barBids G Δ) p) :
    buyerProfit G (barBids G Δ) p ≤
      scOptValue G Finset.univ -
        ∑ j, (scOptValue G Finset.univ - scOptValue G (Finset.univ.erase j)) := by
  obtain ⟨⟨htcap, _, hV, hC⟩, _⟩ := hp
  have := hG.prob
  set B := barBids G Δ
  set f := scOptValue G
  set a : N → ℝ := fun i => (B i).R p.t - G.E i p.t
  have hInt : Integrable (fun D => G.V D (p.s D) - ∑ i, (G.C i (p.s D) + G.E i p.t)) G.μ :=
    hV.sub (integrable_finsetSum _ fun i _ => (hC i).add (integrable_const _))
  have hbp : buyerProfit G B p = scProfit G p - ∑ i, a i := by
    unfold buyerProfit scProfit
    have : (fun D => G.V D (p.s D) - ∑ i, ((B i).P (p.s D) + (B i).R p.t)) =
        fun D => (G.V D (p.s D) - ∑ i, (G.C i (p.s D) + G.E i p.t)) - ∑ i, a i := by
      funext D
      simp only [a, B, barBids, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [this, integral_sub hInt (integrable_const _), integral_const]
    simp
  set S := support p.t
  have hc := (hcons S).1 p ⟨htcap, ‹_›, hV, hC⟩ subset_rfl
  have hl := lemma_1' f hsub S
  have hSdiff : Finset.univ \ S = Finset.univ.filter (fun i => p.t i = 0) := by
    ext i; simp [S, support]
  rw [hSdiff, Finset.sum_filter] at hl
  have hSf : ∑ j ∈ S, Δ j p.t = ∑ j, if p.t j ≠ 0 then Δ j p.t else 0 := by
    simp only [S, support]; rw [Finset.sum_filter]
  rw [hSf] at hc
  have hpt : ∀ i, f Finset.univ - f (Finset.univ.erase i) ≤
      a i + (if p.t i ≠ 0 then Δ i p.t else 0) +
        (if p.t i = 0 then f Finset.univ - f (Finset.univ.erase i) else 0) := by
    intro i
    have hd := hΔ i p.t htcap
    by_cases ht : p.t i = 0
    · have hE := hG.E_zero i p.t ht
      simp only [a, B, barBids, ht, hE]
      split_ifs <;> simp_all
    · by_cases hK : i ∈ contributors G
      · simp only [a, B, barBids, hK, ht]; simp [ht, f]; linarith
      · have : ¬ (f (Finset.univ.erase i) < f Finset.univ) := by
          simpa [contributors, contribSet, f] using hK
        simp only [a, B, barBids, hK, ht]; simp [ht]
        linarith [not_lt.mp this]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpt i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  rw [hbp]
  linarith

-- Prove2me | solution 1 for HotellingEq.claim_15
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:39:45.58418+00:00
-- url     : https://prove2.me/submissions/c6e400a3-e74a-484b-a165-118f54be0f2d

import Definitions.hex_c9.hex_c5.Def_HotellingEq_shiftRight

open HotellingEq MeasureTheory

private def voters : IntInstance where
  R := 1
  R_pos := le_rfl
  Pv := {0}
  Pv_le := by simp
  Pv_nonempty := by simp
  F := fun _ => 1
  F_pos := by simp

private lemma payoff (S : Finset ℝ) (hn : ∀ x ∈ S, 0 ≤ x) (s : ℝ) (hs : 0 ≤ s) :
    utilSet voters.μ S s = if leftNbr S s = ⊥ then 1 else 0 := by
  have right : atomTop voters.μ (upperBd s (rightNbr S s)) = 0 ∧
      (0 : WithTop ℝ) ≤ upperBd s (rightNbr S s) := by
    cases h : rightNbr S s using WithTop.recTopCoe with
    | top => exact ⟨rfl, le_top⟩
    | coe t =>
      have hst := (Finset.mem_filter.mp (Finset.mem_of_min h)).2
      have hm : 0 < mid s t := by unfold mid; linarith
      change massOf voters.μ {mid s t} = 0 ∧ ((0 : ℝ) : WithTop ℝ) ≤ ↑(mid s t)
      simp [massOf, IntInstance.μ, voters, Measure.dirac_apply, Set.indicator, hm.ne, hm.le]
  unfold utilSet utilTriple
  rw [right.1]
  have h0 : ((0 : ℝ) : WithTop ℝ) ≤ upperBd s (rightNbr S s) := right.2
  cases h : leftNbr S s using WithBot.recBotCoe with
  | bot =>
    rw [if_pos rfl]
    change massOf voters.μ (region ⊥ (upperBd s (rightNbr S s))) - 0 / 2 - 0 / 2 = 1
    simp [massOf, IntInstance.μ, voters, Measure.dirac_apply, Set.indicator, region, right.2]
  | coe t =>
    obtain ⟨ht, hts⟩ := Finset.mem_filter.mp (Finset.mem_of_max h)
    have hm : 0 < mid t s := by unfold mid; linarith [hn t ht]
    rw [if_neg (by simp)]
    change massOf voters.μ (region (mid t s) (upperBd s (rightNbr S s))) -
      massOf voters.μ {mid t s} / 2 - 0 / 2 = 0
    simp [massOf, IntInstance.μ, voters, Measure.dirac_apply, Set.indicator, region, hm.ne, hm.not_ge]

private noncomputable def pos (j : ℕ) : ℝ := if j = 1 then 0 else ((j : ℝ) + 3) / 16

private lemma sorted : IsSortedPNE voters 4 pos := by
  have box : ∀ j ∈ Finset.Icc 1 4, pos j ∈ Set.Icc 0 (voters.R : ℝ) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨hl, hu⟩ := hj
    interval_cases j <;> norm_num [pos, voters]
  have hn : ∀ x ∈ profileOf 4 pos, 0 ≤ x := by
    intro x hx; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx; exact (box j hj).1
  have hz : (0 : ℝ) ∈ profileOf 4 pos := Finset.mem_image.mpr ⟨1, by simp, by simp [pos]⟩
  refine ⟨⟨?_, box⟩, ?_⟩
  · intro a ha b hb hab
    have ha' : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a from ha.1)
    have h : (a : ℝ) < b := by exact_mod_cast hab
    have hb' : b ≠ 1 := by have := ha.1; omega
    simp only [pos, if_neg hb']
    split <;> linarith
  · intro s hs x hx hxs
    have hnn : ∀ y ∈ insert x ((profileOf 4 pos).erase s), 0 ≤ y := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | h
      · exact hx.1
      · exact hn _ (Finset.mem_erase.mp h).2
    rw [payoff _ hnn x hx.1, payoff _ hn s (hn _ hs)]
    by_cases e : s = 0
    · subst s
      have he : leftNbr (profileOf 4 pos) 0 = ⊥ := by
        have empty : (profileOf 4 pos).filter (· < 0) = ∅ := by
          ext y; simp; exact fun h => hn y h
        simp [leftNbr, empty]
      rw [if_pos he]; split <;> norm_num
    · have hxp := lt_of_le_of_ne hx.1 (fun h => hxs (h ▸ hz))
      have me : (0 : ℝ) ∈ insert x ((profileOf 4 pos).erase s) :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm e, hz⟩)
      have b := Finset.le_max ((Finset.mem_filter (p := fun z => z < x)).mpr ⟨me,hxp⟩)
      have ne : leftNbr (insert x ((profileOf 4 pos).erase s)) x ≠ ⊥ := by
        intro ee; unfold leftNbr at ee; rw [ee] at b; simp at b
      rw [if_neg ne]; split <;> norm_num

private lemma first : firstOutside voters.R 0 4 pos = some 2 := by
  classical
  have h1 : pos 1 ∈ bit voters.R 0 := by
    refine ⟨by norm_num [pos], by norm_num [pos,voters], 0, by norm_num [pos]⟩
  have h2 : pos 2 ∉ bit voters.R 0 := by
    rintro ⟨_,_,a,h⟩
    norm_num [pos] at h
    have hp : (0 : ℝ) < a := by linarith
    have hq : (a : ℝ) < 1 := by linarith
    exact (show ¬ (0 < a ∧ a < 1) by omega) ⟨by exact_mod_cast hp, by exact_mod_cast hq⟩
  unfold firstOutside
  simp [List.range'_succ, h1, h2]

private lemma grid : nextBit 0 (pos 2) = 1 := by norm_num [nextBit, pos]

theorem solution : ¬ (∀ (I : IntInstance) (m : ℕ) (s0 : ℕ → ℝ) (hs0 : IsSortedPNE I m s0) (t : ℕ) (htm : t + 1 ≤ m) (S : ℕ → ℝ) (hS : S = (a1After I.Pv I.R m s0 t).s)
    (hnh : (a1After I.Pv I.R m s0 t).halted = false) (hSP : IsSortedPNE I m S) (k : ℕ)
    (hk : firstOutside I.R t m S = some k)
    (hk1 : k + 1 ≤ m) (hle : S (k + 1) ≤ nextBit t (S k) - epsOf (t + 1)),
    IsSortedPNE I m (Function.update S (k + 1) (nextBit t (S k) - epsOf (t + 1) / 2))) := by
  intro H
  have h := (H voters 4 pos sorted 0 (by decide) pos rfl rfl sorted 2 first (by decide)
    (by rw [grid]; norm_num [pos, epsOf])).1.1 (show (3 : ℕ) ∈ Set.Icc 1 4 by simp) (show (4 : ℕ) ∈ Set.Icc 1 4 by simp) (by decide)
  rw [grid] at h
  norm_num [Function.update, epsOf, pos] at h

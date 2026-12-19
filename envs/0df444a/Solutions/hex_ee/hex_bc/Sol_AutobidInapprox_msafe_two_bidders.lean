-- Prove2me | solution 1 for AutobidInapprox.msafe_two_bidders
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:14:07.872029+00:00
-- url     : https://prove2.me/submissions/4a9addfb-a372-4751-9c5a-3a140a98a11a

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical
open AutobidInapprox

namespace MTB

def I (a b M : ℝ) : Instance (Fin 2) (Fin 1) :=
  Instance.mk (fun i _ => ![a, b] i) M (fun _ => 0) (fun _ _ => 0)

lemma va (a b M : ℝ) (j : Fin 1) : (I a b M).val 0 j = a := rfl
lemma vb (a b M : ℝ) (j : Fin 1) : (I a b M).val 1 j = b := rfl
lemma IM (a b M : ℝ) : (I a b M).M = M := rfl

lemma one_of_ne (i' : Fin 2) (h : i' ≠ 0) : i' = 1 := by
  fin_cases i'
  · exact absurd rfl h
  · rfl

/-- Unfolded pacing domination for autobidder `0`. -/
lemma pd_iff (a b M m : ℝ) :
    (I a b M).PacingDominated 0 m ↔ ∃ m', m < m' ∧ m' ≤ M ∧
      ∀ mo : ℝ, 1 ≤ mo → mo ≤ M → mo * b ≤ m' * a → mo * b < a := by
  constructor
  · rintro ⟨m', h1, h2, h⟩
    refine ⟨m', h1, h2, fun mo hmo1 hmo2 hle => ?_⟩
    have := h (fun _ => mo) (fun _ _ => ⟨hmo1, hmo2⟩) 0
      (fun i' hi' => by rw [one_of_ne i' hi', vb, va]; exact hle) 1 (by decide)
    rwa [vb, va] at this
  · rintro ⟨m', h1, h2, h⟩
    refine ⟨m', h1, h2, fun mo hmo j hle i' hi' => ?_⟩
    obtain rfl := one_of_ne i' hi'
    have hb1 := hle 1 (by decide)
    have hmo1 := hmo 1 (by decide)
    rw [vb, va] at hb1 ⊢
    exact h (mo 1) hmo1.1 hmo1.2 hb1

end MTB

theorem solution (a b M μ : ℝ) (ha : 0 < a) (hb : 0 < b) (hM : 1 < M) :
    (M * b < a → (Instance.mk (fun i _ => ![a, b] i) M (fun _ => 0) (fun _ _ => 0) :
        Instance (Fin 2) (Fin 1)).msafe μ 0 = (1 - μ) * M) ∧
    (a < b → (Instance.mk (fun i _ => ![a, b] i) M (fun _ => 0) (fun _ _ => 0) :
        Instance (Fin 2) (Fin 1)).msafe μ 0 = (1 - μ) * min M (b / a)) ∧
    (b ≤ a → a ≤ M * b → (Instance.mk (fun i _ => ![a, b] i) M (fun _ => 0) (fun _ _ => 0) :
        Instance (Fin 2) (Fin 1)).msafe μ 0 = 0) := by
  change (M * b < a → (MTB.I a b M).msafe μ 0 = (1 - μ) * M) ∧
    (a < b → (MTB.I a b M).msafe μ 0 = (1 - μ) * min M (b / a)) ∧
    (b ≤ a → a ≤ M * b → (MTB.I a b M).msafe μ 0 = 0)
  refine ⟨fun hab => ?_, fun hab => ?_, fun h1 h2 => ?_⟩
  · -- autobidder 0 always wins
    have hset : {mi | 1 ≤ mi ∧ (MTB.I a b M).PacingDominated 0 mi} = Set.Ico 1 M := by
      ext mi
      simp only [Set.mem_ofPred_eq, Set.mem_Ico, MTB.pd_iff]
      constructor
      · rintro ⟨h1, m', hm', hm'M, -⟩; exact ⟨h1, lt_of_lt_of_le hm' hm'M⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, M, h2, le_rfl, fun mo _ hmo2 _ => ?_⟩
        nlinarith
    unfold Instance.msafe
    rw [hset, csSup_Ico hM]
  · -- multipliers below `b/a` never win
    have hL : 1 < min M (b / a) := lt_min hM (by rw [one_lt_div ha]; exact hab)
    have hset : {mi | 1 ≤ mi ∧ (MTB.I a b M).PacingDominated 0 mi} =
        Set.Ico 1 (min M (b / a)) := by
      ext mi
      simp only [Set.mem_ofPred_eq, Set.mem_Ico, MTB.pd_iff]
      constructor
      · rintro ⟨h1, m', hm', hm'M, h⟩
        refine ⟨h1, lt_min (lt_of_lt_of_le hm' hm'M) ?_⟩
        have hlt : m' * a < b := by
          by_contra hge
          push Not at hge
          have := h 1 le_rfl hM.le (by linarith)
          linarith
        have : m' < b / a := by rw [lt_div_iff₀ ha]; exact hlt
        linarith
      · rintro ⟨h1, h2⟩
        refine ⟨h1, (mi + min M (b / a)) / 2, by linarith, ?_, fun mo hmo1 _ hle => ?_⟩
        · have := min_le_left M (b / a); linarith
        · exfalso
          have hm' : (mi + min M (b / a)) / 2 < b / a := by
            have := min_le_right M (b / a); linarith
          rw [lt_div_iff₀ ha] at hm'
          nlinarith
    unfold Instance.msafe
    rw [hset, csSup_Ico hL]
  · -- contested regime: nothing is pacing dominated
    have hset : {mi | 1 ≤ mi ∧ (MTB.I a b M).PacingDominated 0 mi} = ∅ := by
      ext mi
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, MTB.pd_iff]
      rintro h1 ⟨m', hm', -, h⟩
      have hab : 1 ≤ a / b := by rw [le_div_iff₀ hb]; linarith
      have habM : a / b ≤ M := by rw [div_le_iff₀ hb]; linarith
      have e : a / b * b = a := by field_simp
      have := h (a / b) hab habM (by rw [e]; nlinarith)
      linarith
    unfold Instance.msafe
    rw [hset, Real.sSup_empty, mul_zero]

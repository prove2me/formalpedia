-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P89.banked_transition_laws
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:13:16.845852+00:00
-- url     : https://prove2.me/submissions/dc07a95a-b1ab-4ffd-9898-3ecdd6f5e852

import Definitions.hex_08.hex_59.Def_QAlgorithms_Papers_Independent_Intakenext100_P89

set_option autoImplicit false

open scoped BigOperators
open QAlgorithms.Papers.Independent.Information100.P54 (binomialMass)
open QAlgorithms.Papers.Independent.Intakenext100.P89

private theorem p2m_countLaw_eq_binomialMass (n : ℕ) (p : ℝ) (x : ℕ) :
    countLaw n p x = binomialMass n p x := by
  classical
  let e : Finset (Fin n) ≃ (Fin n → Bool) :=
    { toFun := fun s i => decide (i ∈ s)
      invFun := fun z => Finset.univ.filter (fun i => z i = true)
      left_inv := by
        intro s
        ext i
        simp
      right_inv := by
        intro z
        funext i
        cases h : z i <;> simp [h] }
  have hs (s : Finset (Fin n)) : successes (e s) = s.card := by
    simp [successes, e]
  have hw (s : Finset (Fin n)) :
      copiesWeight (QAlgorithms.Papers.Independent.Information100.P56.bernoulli p) n (e s) =
      p ^ s.card * (1 - p) ^ (n - s.card) := by
    simp [copiesWeight, QAlgorithms.Papers.Independent.Information100.P56.bernoulli,
      e, Finset.prod_ite, Finset.filter_not,
      Finset.card_sdiff]
  unfold countLaw binomialMass
  rw [← e.sum_comp]
  simp_rw [hs, hw]
  rw [← Finset.sum_filter]
  calc
    (∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card = x),
        p ^ s.card * (1 - p) ^ (n - s.card)) =
      ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card = x),
        p ^ x * (1 - p) ^ (n - x) := by
      apply Finset.sum_congr rfl
      intro s hsx
      rw [(Finset.mem_filter.mp hsx).2]
    _ = (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x) := by
      simp [Finset.univ_filter_card_eq, Finset.card_powersetCard, nsmul_eq_mul, mul_assoc]


theorem solution (d : Devices) (nSources y y1 y2 l x : ℕ) (hl : 0 < l) :
    countLaw (nSources / 6) (ghzSuccess d) x =
      binomialMass (nSources / 6) (ghzSuccess d) x ∧
    countLaw y (chipSurvival d * etaGHZ d) x =
      binomialMass y (chipSurvival d * etaGHZ d) x ∧
    countLaw (min y1 y2) (bankFusionSuccess d l) x =
      binomialMass (min y1 y2) (bankFusionSuccess d l) x := by
  exact ⟨p2m_countLaw_eq_binomialMass _ _ _,
    p2m_countLaw_eq_binomialMass _ _ _, p2m_countLaw_eq_binomialMass _ _ _⟩

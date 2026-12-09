-- Prove2me | solution 1 for Chemla2026.zero_bids
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T09:46:05.899785+00:00
-- url     : https://prove2.me/submissions/ea308262-7c0d-4478-9329-36bdc9dc9d09

import Definitions.hex_b5.hex_cf.Def_Chemla2026_Defs
import Mathlib

open Chemla2026

namespace ChemlaZeroAux

lemma winProb_nonneg {N : ℕ} {c : Fin N → ℕ} (b : Profile c) (i : Fin N) : 0 ≤ winProb b i := by
  unfold winProb
  split_ifs
  · positivity
  · exact le_refl _

lemma winProb_le_one {N : ℕ} {c : Fin N → ℕ} (b : Profile c) (i : Fin N) : winProb b i ≤ 1 := by
  unfold winProb
  split_ifs with h
  · have hpos : 1 ≤ ((Finset.univ.filter fun j => (b j : ℕ) = topIdx b).card : ℝ) := by
      have : 1 ≤ (Finset.univ.filter fun j => (b j : ℕ) = topIdx b).card :=
        Finset.card_pos.mpr ⟨i, by simp [h]⟩
      exact_mod_cast this
    rw [div_le_one (by linarith)]
    exact hpos
  · norm_num

lemma payoff_le (J : ℕ) (η : ℝ) (hη : 0 < η) (b : Profile (fun _ : Fin 2 => J)) (i : Fin 2) :
    payoff η b i ≤ J * η := by
  unfold payoff
  have h1 := winProb_nonneg b i
  have h2 := winProb_le_one b i
  have hx : ((b i : ℕ) : ℝ) ≤ J := by
    have h := (b i).isLt
    have h' : (b i : ℕ) ≤ J := by simpa [Nat.lt_succ_iff] using h
    exact_mod_cast h'
  have hx0 : (0 : ℝ) ≤ ((b i : ℕ) : ℝ) := by positivity
  have : ((J : ℕ) : ℝ) - ((b i : ℕ) : ℝ) ≤ J := by linarith
  have h3 : 0 ≤ (((J : ℕ) : ℝ) - ((b i : ℕ) : ℝ)) * η := by
    apply mul_nonneg _ hη.le; linarith
  calc (((J : ℕ) : ℝ) - ((b i : ℕ) : ℝ)) * η * winProb b i
      ≤ (((J : ℕ) : ℝ) - ((b i : ℕ) : ℝ)) * η * 1 := by
        exact mul_le_mul_of_nonneg_left h2 h3
    _ ≤ J * η := by nlinarith

end ChemlaZeroAux

open ChemlaZeroAux in
theorem solution (J : ℕ) (η : ℝ) (hη : 0 < η) :
    let p : Fin (J + 1) → ℝ := fun x => if x = 0 then 1 else 0
    Chemla2026.IsDist (fun b : Chemla2026.Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) ∧
    Chemla2026.swapGap η (fun b : Chemla2026.Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) 0 ≤ J * η / 2 ∧
    Chemla2026.swapGap η (fun b : Chemla2026.Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) 1 ≤ J * η / 2 ∧
    Chemla2026.shortfall η (fun b : Chemla2026.Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) J = J * η := by
  intro p
  set b0 : Profile (fun _ : Fin 2 => J) := fun _ => 0 with hb0
  have hμ : (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) =
      fun b => if b = b0 then 1 else 0 := by
    funext b
    simp only [p]
    by_cases h : b = b0
    · subst h; simp [hb0]
    · rw [if_neg h]
      have : b 0 ≠ 0 ∨ b 1 ≠ 0 := by
        by_contra hc
        push Not at hc
        apply h
        funext k
        fin_cases k
        · exact hc.1
        · exact hc.2
      rcases this with h0 | h1
      · simp [h0]
      · simp [h1]
  have hsum : ∀ f : Profile (fun _ : Fin 2 => J) → ℝ,
      ∑ b, (if b = b0 then (1:ℝ) else 0) * f b = f b0 := by
    intro f
    simp
  have htop : topIdx b0 = 0 := by
    simp [topIdx, hb0]
  have hpay0 : ∀ i : Fin 2, payoff η b0 i = J * η / 2 := by
    intro i
    simp only [payoff, winProb, htop]
    have hb : ∀ j : Fin 2, ((b0 j : Fin (J + 1)) : ℕ) = 0 := fun j => by simp [hb0]
    simp only [hb, if_true]
    simp
    ring
  have hgap : ∀ i : Fin 2,
      swapGap η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) i ≤ J * η / 2 := by
    intro i
    unfold swapGap
    apply ciSup_le
    intro φ
    unfold swapGain
    rw [hμ, hsum, hpay0]
    have := payoff_le J η hη (Function.update b0 i (φ (b0 i))) i
    linarith
  refine ⟨?_, hgap 0, hgap 1, ?_⟩
  · rw [hμ]
    refine ⟨fun b => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp
  · unfold shortfall
    rw [hμ, hsum, htop]
    simp
    exact (mul_pos (by positivity) hη).le |> fun _ => by
      rcases Nat.eq_zero_or_pos J with hJ | hJ
      · simp [hJ]
      · have : (0:ℝ) ≤ J * η := by positivity
        simp [this]

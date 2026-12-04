-- Prove2me | solution 1 for SmallLossGraph.proof_thm_3_4_unbiased
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T00:55:27.190705+00:00
-- url     : https://prove2.me/submissions/7e89c13b-3795-45e4-a447-c7d47dbbe232

import Mathlib
import Definitions.hex_dc.hex_fb.Def_SmallLossGraph_Protocol
import Definitions.hex_7b.hex_15.Def_SmallLossGraph_Freezing
open scoped BigOperators

open SmallLossGraph

namespace SmallLossGraphAux

theorem mem_closedNbhd {d : ℕ} (G : SimpleGraph (Fin d)) (i j : Fin d) :
    j ∈ closedNbhd G i ↔ j = i ∨ G.Adj i j := by
  unfold closedNbhd
  simp

theorem mem_frozen {d : ℕ} (G : SimpleGraph (Fin d)) (p : Fin d → ℝ) (γ γ' : ℝ) (i : Fin d) :
    i ∈ frozen G p γ γ' ↔ ∃ k, i ∈ frozenStep G p γ γ' k := by
  unfold frozen
  simp

theorem mem_propStep {d : ℕ} (G : SimpleGraph (Fin d)) (p : Fin d → ℝ) (γ' : ℝ)
    (U : Finset (Fin d)) (i : Fin d) :
    i ∈ propStep G p γ' U ↔ i ∉ U ∧ ∑ j ∈ closedNbhd G i \ U, p j < γ' := by
  unfold propStep
  simp

theorem mem_before {d : ℕ} (G : SimpleGraph (Fin d)) (p : Fin d → ℝ) (γ γ' : ℝ) (k : ℕ)
    (i : Fin d) :
    i ∈ frozenBefore G p γ γ' (k + 1) ↔ ∃ m, m ≤ k ∧ i ∈ frozenStep G p γ γ' m := by
  induction k with
  | zero =>
    constructor
    · intro h
      exact ⟨0, le_refl 0, h⟩
    · rintro ⟨m, hm, h⟩
      obtain rfl : m = 0 := Nat.le_zero.mp hm
      exact h
  | succ k ih =>
    have e : frozenBefore G p γ γ' (k + 2) = frozenBefore G p γ γ' (k + 1) ∪
        propStep G p γ' (frozenBefore G p γ γ' (k + 1)) := rfl
    have e2 : frozenStep G p γ γ' (k + 1) =
        propStep G p γ' (frozenBefore G p γ γ' (k + 1)) := rfl
    rw [e, Finset.mem_union, ih, ← e2]
    constructor
    · rintro (⟨m, hm, h⟩ | h)
      · exact ⟨m, Nat.le_succ_of_le hm, h⟩
      · exact ⟨k + 1, le_refl _, h⟩
    · rintro ⟨m, hm, h⟩
      rcases Nat.lt_or_ge m (k + 1) with h' | h'
      · exact Or.inl ⟨m, Nat.lt_succ_iff.mp h', h⟩
      · obtain rfl : m = k + 1 := le_antisymm hm h'
        exact Or.inr h

theorem stab {d : ℕ} (G : SimpleGraph (Fin d)) (p : Fin d → ℝ) (γ γ' : ℝ) :
    ∃ K, frozenBefore G p γ γ' (K + 1) = frozen G p γ γ' := by
  classical
  have hch : ∀ i : Fin d, ∃ k, i ∈ frozen G p γ γ' → i ∈ frozenStep G p γ γ' k := by
    intro i
    by_cases hi : i ∈ frozen G p γ γ'
    · obtain ⟨k, hk⟩ := (mem_frozen G p γ γ' i).mp hi
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose kf hkf using hch
  refine ⟨Finset.univ.sup kf, ?_⟩
  ext i
  rw [mem_before, mem_frozen]
  constructor
  · rintro ⟨m, -, h⟩
    exact ⟨m, h⟩
  · intro h
    exact ⟨kf i, Finset.le_sup (Finset.mem_univ i), hkf i ((mem_frozen G p γ γ' i).mpr h)⟩

theorem unfrozen_mass {d : ℕ} (G : SimpleGraph (Fin d)) (p : Fin d → ℝ) (γ γ' : ℝ) (i : Fin d)
    (hi : i ∉ frozen G p γ γ') :
    γ' ≤ ∑ j ∈ closedNbhd G i \ frozen G p γ γ', p j := by
  obtain ⟨K, hK⟩ := stab G p γ γ'
  have h1 : i ∉ frozenStep G p γ γ' (K + 1) := fun h => hi ((mem_frozen G p γ γ' i).mpr ⟨_, h⟩)
  have e2 : frozenStep G p γ γ' (K + 1) =
      propStep G p γ' (frozenBefore G p γ γ' (K + 1)) := rfl
  rw [e2, hK, mem_propStep] at h1
  by_contra hc
  push Not at hc
  exact h1 ⟨hi, hc⟩

theorem sampling_facts {d : ℕ} (G : SimpleGraph (Fin d)) (p : Fin d → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (γ γ' : ℝ) :
    (∀ j, 0 ≤ sampling G p γ γ' j) ∧
      ∀ j, j ∉ frozen G p γ γ' → p j ≤ sampling G p γ γ' j := by
  classical
  have hm0 : 0 ≤ ∑ j ∈ frozen G p γ γ', p j := Finset.sum_nonneg fun j _ => hp0 j
  constructor
  · intro j
    unfold sampling
    split_ifs with h1 h2
    · exact hp0 j
    · exact le_refl _
    · exact div_nonneg (hp0 j) (by push Not at h1; exact h1.le)
  · intro j hj
    unfold sampling
    split_ifs with h1
    · exact le_refl _
    · push Not at h1
      rw [le_div_iff₀ h1]
      nlinarith [hp0 j]

theorem obs_ge {d : ℕ} (G : SimpleGraph (Fin d)) (p : Fin d → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (γ γ' : ℝ) (i : Fin d) (hi : i ∉ frozen G p γ γ') :
    γ' ≤ obsProb G p γ γ' i := by
  classical
  obtain ⟨hs0, hs1⟩ := sampling_facts G p hp0 hp1 γ γ'
  have h1 := unfrozen_mass G p γ γ' i hi
  have h2 : ∑ j ∈ closedNbhd G i \ frozen G p γ γ', p j ≤
      ∑ j ∈ closedNbhd G i \ frozen G p γ γ', sampling G p γ γ' j :=
    Finset.sum_le_sum fun j hj => hs1 j (Finset.mem_sdiff.mp hj).2
  have h3 : ∑ j ∈ closedNbhd G i \ frozen G p γ γ', sampling G p γ γ' j ≤
      ∑ j ∈ closedNbhd G i, sampling G p γ γ' j :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun j _ _ => hs0 j)
  unfold obsProb
  linarith

theorem gammaPrime_pos {d : ℕ} (G : SimpleGraph (Fin d)) (α : ℕ) (hα : IndepBound G α)
    (ε' : ℝ) (hε' : 0 < ε') (i : Fin d) : 0 < gammaPrime ε' α := by
  have h1 : ({i} : Finset (Fin d)).card ≤ α := hα {i} (by
    rw [Finset.coe_singleton]
    exact Set.pairwise_singleton _ _)
  rw [Finset.card_singleton] at h1
  have h2 : (1 : ℝ) ≤ α := by exact_mod_cast h1
  unfold gammaPrime gamma
  positivity

end SmallLossGraphAux

theorem solution {d : ℕ} (G : SimpleGraph (Fin d)) (α : ℕ) (hα : IndepBound G α)
    (p : Fin d → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (ℓ : Fin d → ℝ) (hℓ : ∀ i, ℓ i ∈ Set.Icc (0 : ℝ) 1) (ε' : ℝ) (hε' : 0 < ε') (i : Fin d)
    (hi : i ∉ frozen G p (gamma ε' α) (gammaPrime ε' α)) :
    ∑ j, sampling G p (gamma ε' α) (gammaPrime ε' α) j *
        estLoss G ℓ p (gamma ε' α) (gammaPrime ε' α) j i = ℓ i := by
  classical
  open SmallLossGraphAux in
  have hg := gammaPrime_pos G α hα ε' hε' i
  have hW := obs_ge G p hp0 hp1 (gamma ε' α) (gammaPrime ε' α) i hi
  have hWpos : 0 < obsProb G p (gamma ε' α) (gammaPrime ε' α) i := lt_of_lt_of_le hg hW
  have hterm : ∀ j, sampling G p (gamma ε' α) (gammaPrime ε' α) j *
      estLoss G ℓ p (gamma ε' α) (gammaPrime ε' α) j i =
      (if j ∈ closedNbhd G i then sampling G p (gamma ε' α) (gammaPrime ε' α) j else 0) *
        (ℓ i / obsProb G p (gamma ε' α) (gammaPrime ε' α) i) := by
    intro j
    have hsym : i ∈ closedNbhd G j ↔ j ∈ closedNbhd G i := by
      rw [mem_closedNbhd, mem_closedNbhd]
      constructor
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact Or.inr h.symm
    unfold estLoss
    by_cases hj : j ∈ closedNbhd G i
    · rw [if_pos ⟨hsym.mpr hj, hi⟩, if_pos hj]
    · rw [if_neg (fun h => hj (hsym.mp h.1)), if_neg hj]
      ring
  simp only [hterm]
  rw [← Finset.sum_mul, Finset.sum_ite_mem, Finset.univ_inter]
  have : ∑ j ∈ closedNbhd G i, sampling G p (gamma ε' α) (gammaPrime ε' α) j =
      obsProb G p (gamma ε' α) (gammaPrime ε' α) i := rfl
  rw [this]
  field_simp

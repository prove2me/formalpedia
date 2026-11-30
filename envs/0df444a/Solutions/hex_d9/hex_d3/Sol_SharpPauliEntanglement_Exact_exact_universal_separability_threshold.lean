-- Prove2me | solution 1 for SharpPauliEntanglement.Exact.exact_universal_separability_threshold
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:00:29.795455+00:00
-- url     : https://prove2.me/submissions/5a13a554-82ca-447a-abd6-93b3f0cc1e07

import Theorems.hex_ec.hex_13.Thm_SharpPauliEntanglement_Exact_gibbs_decomposition
import Theorems.hex_43.hex_69.Thm_SharpPauliEntanglement_Exact_inclusion_exclusion_pauli_norm
import Theorems.hex_91.hex_36.Thm_SharpPauliEntanglement_Exact_positivity_at_tree_threshold
import Theorems.hex_b5.hex_57.Thm_SharpPauliEntanglement_Exact_polymer_threshold_identity
import Theorems.hex_da.hex_1f.Thm_SharpPauliEntanglement_Exact_anti_le_overlap
import Theorems.hex_0b.hex_dd.Thm_SharpPauliEntanglement_Exact_threshold_params
import Theorems.hex_ac.hex_1d.Thm_SharpPauliEntanglement_Exact_entangled_tree_witness

set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
open scoped BigOperators

open SharpPauliEntanglement.Exact

theorem solution (Δ : ℕ) (hΔ : 2 ≤ Δ)
    (J β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) :
    ((∀ (n m : ℕ) (H : PauliHamiltonian (Fin n) (Fin m)),
      (∀ i, |H.coeff i| ≤ J) → DegreeBound (overlapGraph H) Δ →
      β * J ≤ criticalZ Δ → PauliSeparable (gibbs (hamiltonian H) β)) ∧
    (criticalZ Δ < β * J →
      ∃ (n m : ℕ) (H : PauliHamiltonian (Fin n) (Fin m)),
        (∀ i, |H.coeff i| = J) ∧ DegreeBound (overlapGraph H) Δ ∧
        (∀ i j, Commute (pauliOp (H.term i)) (pauliOp (H.term j))) ∧
        ¬ FullySeparable (gibbs (hamiltonian H) β))) := by
  refine ⟨?_, fun hz => entangled_tree_witness Δ hΔ J β hJ hβ hz⟩
  intro n m H hcoeff hdeg htemp
  obtain ⟨hx0, -, -, ht0, -, -, -, -⟩ := threshold_params Δ hΔ
  have hred := anti_le_overlap H
  have hw : ∀ γ : Finset (Fin m), 0 ≤ redWeight (antiGraph H) Δ γ := by
    intro γ
    unfold redWeight
    refine Finset.prod_nonneg (fun C _ => ?_)
    split_ifs
    · unfold eta alpha
      positivity
    · exact zero_le_one
  have hr : ∀ γ : Finset (Fin m), ConnectedSet (overlapGraph H) γ →
      pauliNorm (inclusionExclusion H β γ) ≤
        criticalT Δ ^ γ.card * redWeight (antiGraph H) Δ γ := by
    intro γ hγ
    rcases eq_or_lt_of_le hβ with h0 | hβpos
    · -- β = 0: every inclusion–exclusion block of a nonempty set vanishes
      subst h0
      have hD : inclusionExclusion H 0 γ = 0 := by
        have hN : ∀ B : Finset (Fin m), normalizedExp H 0 B = 1 := by
          intro B
          simp [normalizedExp, termZ]
        simp only [inclusionExclusion, hN]
        have key : ∑ B ∈ γ.powerset, ((-1 : ℂ) ^ (γ.card - B.card)) = 0 := by
          have h1 := Finset.sum_powerset_neg_one_pow_card_of_nonempty hγ.1
          have h2 : ∀ B ∈ γ.powerset, ((-1 : ℂ) ^ (γ.card - B.card)) =
              (-1 : ℂ) ^ γ.card * (-1 : ℂ) ^ B.card := by
            intro B hB
            have hle := Finset.card_le_card (Finset.mem_powerset.1 hB)
            rw [← pow_add]
            rcases Nat.even_or_odd (γ.card - B.card + 0) with he | ho
            · have : Even (γ.card + B.card) := by
                have : γ.card + B.card = (γ.card - B.card) + 2 * B.card := by omega
                rw [this]; exact he.add (even_two_mul _)
              rw [Even.neg_one_pow (by simpa using he), Even.neg_one_pow this]
            · have : Odd (γ.card + B.card) := by
                have : γ.card + B.card = (γ.card - B.card) + 2 * B.card := by omega
                rw [this]; exact (by simpa using ho : Odd (γ.card - B.card)).add_even (even_two_mul _)
              rw [Odd.neg_one_pow (by simpa using ho), Odd.neg_one_pow this]
          rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
          have h1' : ∑ B ∈ γ.powerset, ((-1 : ℂ) ^ B.card) = 0 := by exact_mod_cast h1
          rw [h1', mul_zero]
        rw [← Finset.sum_smul, key, zero_smul]
      rw [hD]
      have : pauliNorm (0 : Op (Fin n)) = 0 := by
        simp [pauliNorm, pauliCoeff, normalizedTrace]
      rw [this]
      exact mul_nonneg (pow_nonneg ht0.le _) (hw γ)
    · rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        obtain ⟨i, -⟩ := hγ.1
        exact i.elim0
      · exact inclusion_exclusion_pauli_norm H Δ hΔ hm J β hJ hβpos hcoeff hdeg htemp γ
  have hpos : ∀ S : Finset (Fin m), 0 ≤ polymerPolynomial (overlapGraph H)
      (fun γ => criticalT Δ ^ γ.card * redWeight (antiGraph H) Δ γ) S := by
    intro S
    rw [polymer_threshold_identity _ _ hred Δ _ S]
    exact (positivity_at_tree_threshold _ _ hred Δ hΔ hdeg S _ ht0.le le_rfl).le
  exact (gibbs_decomposition H β hβ _ hr).2.2 hpos

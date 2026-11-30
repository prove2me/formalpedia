-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.gaussianWeight_card_factor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:33:06.012902+00:00
-- url     : https://prove2.me/submissions/6876b0e1-8fef-4d83-992b-daca99e28c3b

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_d6.hex_00.Thm_Auto_aux_gaussianDominationWeight_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
open Auto.aux_inductPositiveTerms
namespace Auto.aux_inductPositiveTerms
theorem _root_.solution
    {n : ℕ} (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (m : Fin 2 → ℕ) :
    (∑ _b : {b // b ∈ w.B},
      aux_gaussianDominationWeight m *
        (1 + (aux_natPairWeight m : ℝ)) ^ (2 : ℕ)) ≤
      C_gaussianDominationCombinedCard *
        (aux_gaussianDominationWeight m *
          (1 + (aux_natPairWeight m : ℝ)) ^ (2 : ℕ)) := by
  classical
  let f : (Fin 2 → ℕ) → ℝ := fun q =>
    aux_gaussianDominationWeight q *
      (1 + (aux_natPairWeight q : ℝ)) ^ (2 : ℕ)
  have hf_nonneg (q : Fin 2 → ℕ) : 0 ≤ f q := by
    exact mul_nonneg (aux_gaussianDominationWeight_nonneg q) (sq_nonneg _)
  have hcard : (w.B.card : ℝ) ≤ C_gaussianDominationCombinedCard := by
    exact_mod_cast w.card_le
  have hsubcard : (Finset.univ : Finset {b // b ∈ w.B}).card = w.B.card := by
    simp
  change (∑ _b : {b // b ∈ w.B}, f m) ≤ _
  rw [Finset.sum_const, nsmul_eq_mul, hsubcard]
  exact mul_le_mul_of_nonneg_right hcard (hf_nonneg m)
end Auto.aux_inductPositiveTerms

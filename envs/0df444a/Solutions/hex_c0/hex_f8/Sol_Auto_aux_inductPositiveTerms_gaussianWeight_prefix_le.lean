-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.gaussianWeight_prefix_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:33:06.63426+00:00
-- url     : https://prove2.me/submissions/2d3b0b79-e7a0-4782-ad8c-13470789eadc

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_d6.hex_00.Thm_Auto_aux_gaussianDominationWeight_nonneg
public import Theorems.hex_7c.hex_db.Thm_Auto_aux_gaussianDominationWeight_secondMoment_le_two_pow_ten
public import Theorems.hex_8b.hex_ad.Thm_Auto_aux_gaussianDominationWeight_secondMoment_summable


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
theorem _root_.solution (N : ℕ) :
    (∑ r ∈ Finset.range N,
      aux_gaussianDominationWeight (finTwoNatEnum r) *
        (1 + (aux_natPairWeight (finTwoNatEnum r) : ℝ)) ^ (2 : ℕ)) ≤
      (2 : ℝ) ^ (10 : ℕ) := by
  let W : (Fin 2 → ℕ) → ℝ := fun q =>
    aux_gaussianDominationWeight q *
      (1 + (aux_natPairWeight q : ℝ)) ^ (2 : ℕ)
  have hW (q : Fin 2 → ℕ) : 0 ≤ W q := by
    dsimp [W]
    exact mul_nonneg (aux_gaussianDominationWeight_nonneg q) (sq_nonneg _)
  have hsum : Summable W :=
    aux_gaussianDominationWeight_secondMoment_summable
  have hsumEnum : Summable (fun r : ℕ => W (finTwoNatEnum r)) :=
    finTwoNatEnum.summable_iff.mpr hsum
  change (∑ r ∈ Finset.range N, W (finTwoNatEnum r)) ≤ _
  calc
    _ ≤ ∑' r : ℕ, W (finTwoNatEnum r) :=
      hsumEnum.sum_le_tsum _ (fun r _ => hW _)
    _ = ∑' q : Fin 2 → ℕ, W q := finTwoNatEnum.tsum_eq W
    _ ≤ (2 : ℝ) ^ (10 : ℕ) :=
      aux_gaussianDominationWeight_secondMoment_le_two_pow_ten
end Auto.aux_inductPositiveTerms

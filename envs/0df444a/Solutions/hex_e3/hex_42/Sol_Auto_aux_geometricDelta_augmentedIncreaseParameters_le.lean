-- Prove2me | solution 1 for Auto.aux_geometricDelta_augmentedIncreaseParameters_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:29:11.023712+00:00
-- url     : https://prove2.me/submissions/d6946b47-20aa-45f3-9e88-aec338df9390

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_aa.hex_19.Thm_Auto_aux_sequenceDistance_self_eq_zero

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    {hkn : γ.k ≤ n - 1} (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C) (b : ℕ) (hb : b ∈ w.B)
    (m : Fin 2 → ℕ) :
    geometricDelta (aux_augmentedIncreaseParameters γ i ι w b hb m) ≤
      (1 + C_gaussianDominationCombinedDistance) *
        (geometricDelta γ + ι.1.1.natAbs + aux_natPairWeight m) := by
  let d : Fin γ.k → ℕ := fun q =>
    (sequencePairDistance (γ.scales q)).untop (ne_of_lt (γ.finite_distance q))
  let dp : ℕ := (sequencePairDistance (w.scales b m)).untop (by
    have h := w.distance_bound b hb m
    apply ne_of_lt (lt_of_le_of_lt h ?_)
    norm_cast
    exact WithTop.coe_lt_top _)
  let u : Fin γ.k → ℕ := fun q =>
    (sequencePairDistance (aux_augmentedIncreaseScales γ i ι w b m q.castSucc)).untop
      (ne_of_lt (aux_augmentedIncreaseScales_finite_distance γ i ι w b hb m q.castSucc))
  let da : ℕ := (sequencePairDistance (aux_sigmaScalePair γ ι i)).untop
    (ne_of_lt (aux_sequenceDistance_self_lt_top
      (fun j => (Real.sqrt 2)⁻¹ * aux_sigmaScale γ ι i j)))
  have hαzero : sequencePairDistance (aux_sigmaScalePair γ ι i) = 0 := by
    change SequenceDistance (fun j => (Real.sqrt 2)⁻¹ * aux_sigmaScale γ ι i j)
      (fun j => (Real.sqrt 2)⁻¹ * aux_sigmaScale γ ι i j) = 0
    exact aux_sequenceDistance_self_eq_zero (fun j => (Real.sqrt 2)⁻¹ * aux_sigmaScale γ ι i j)
  have hda : da = 0 := by simp [da, hαzero]
  have hu_i : u i = dp := by
    simp [u, dp, aux_augmentedIncreaseScales]
  have hu_le (q : Fin γ.k) (hqi : q ≠ i) : u q ≤ d q := by
    by_cases hlt : q < i
    · simp [u, d, aux_augmentedIncreaseScales, hlt]
    · have hshift :
          SequenceDistance (fun j => γ.scales q 0 (j - 1))
            (fun j => γ.scales q 1 (j - 1)) ≤
              SequenceDistance (γ.scales q 0) (γ.scales q 1) :=
        aux_sequenceDistance_common_shift_le (γ.scales q 0) (γ.scales q 1) (-1)
      simp only [u, d, aux_augmentedIncreaseScales, Fin.lastCases_castSucc, hlt, if_false, hqi]
      apply WithTop.coe_le_coe.mp
      simpa only [sequencePairDistance, WithTop.coe_untop] using hshift
  have hrest : (∑ q ∈ Finset.univ.erase i, u q) ≤
      ∑ q ∈ Finset.univ.erase i, d q := by
    apply Finset.sum_le_sum
    intro q hq
    exact hu_le q (Finset.mem_erase.mp hq).1
  have hsum_u : (∑ q, u q) = (∑ q ∈ Finset.univ.erase i, u q) + dp := by
    rw [← Finset.sum_erase_add Finset.univ u (Finset.mem_univ i), hu_i]
  have hsum_d : (∑ q, d q) = (∑ q ∈ Finset.univ.erase i, d q) + d i := by
    rw [← Finset.sum_erase_add Finset.univ d (Finset.mem_univ i)]
  have hsum_le : (∑ q, u q) ≤ (∑ q, d q) + dp := by
    rw [hsum_u, hsum_d]
    omega
  have hdelta : geometricDelta γ = 1 + ∑ q, d q := by
    simp [geometricDelta, d]
  have htilde : geometricDelta (aux_augmentedIncreaseParameters γ i ι w b hb m) =
      1 + (∑ q, u q) + da := by
    unfold geometricDelta aux_augmentedIncreaseParameters
    rw [Fin.sum_univ_castSucc]
    simp [aux_augmentedIncreaseScales, u, da]
    omega
  let P : ℕ := geometricDelta γ + ι.1.1.natAbs + aux_natPairWeight m
  have hpfinite : sequencePairDistance (w.scales b m) < ⊤ :=
    lt_of_le_of_lt (w.distance_bound b hb m) (by
      norm_cast
      exact WithTop.coe_lt_top _)
  have hdp : dp ≤ C_gaussianDominationCombinedDistance * P := by
    have hdist := w.distance_bound b hb m
    rw [← WithTop.coe_untop _ (ne_of_lt hpfinite)] at hdist
    norm_cast at hdist ⊢
    simpa [dp, P] using hdist
  calc
    geometricDelta (aux_augmentedIncreaseParameters γ i ι w b hb m) =
        1 + (∑ q, u q) + da := htilde
    _ ≤ 1 + ((∑ q, d q) + dp) + 0 := by omega
    _ = geometricDelta γ + dp := by omega
    _ ≤ geometricDelta γ + C_gaussianDominationCombinedDistance * P :=
      Nat.add_le_add_left hdp _
    _ ≤ P + C_gaussianDominationCombinedDistance * P := by
      apply Nat.add_le_add_right
      dsimp [P]
      omega
    _ = (1 + C_gaussianDominationCombinedDistance) * P := by
      simp [Nat.add_mul]
end Auto

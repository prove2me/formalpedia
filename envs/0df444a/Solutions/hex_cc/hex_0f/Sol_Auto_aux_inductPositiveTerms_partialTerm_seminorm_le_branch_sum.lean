-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.partialTerm_seminorm_le_branch_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:36:10.334028+00:00
-- url     : https://prove2.me/submissions/769eee5b-933c-4be3-aa39-547befd04108

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_23.hex_27.Thm_Auto_aux_inductPositiveTerms_gaussianPartialTerm_tensorSquareExtension_eq_sum
public import Theorems.hex_ac.hex_4f.Thm_Auto_aux_inductPositiveTerms_gaussianBase_terminal_mem
public import Theorems.hex_10.hex_2c.Thm_Auto_aux_inductPositiveTerms_gaussianBase_IPT_bound
public import Theorems.hex_c2.hex_2a.Thm_Auto_aux_inductPositiveTerms_kernelSequenceSeminorm_fintype_sum_const_mul_le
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
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) {C : ℝ}
    (hC : 1 ≤ C)
    (hIPT : InductPositiveTerms n (k + 1) C (by omega) (by omega) hC)
    (γ : GeometricParameters n) (hγ : γ.k = k)
    (i : Fin γ.k) (ι : MultiplierIndex γ)
    (w : aux_GaussianDominationWitness γ (by simpa [hγ] using hkn) i ι
      C_gaussianDominationCombined)
    (N : ℕ) :
    kernelSequenceSeminorm n (γ.k + 1) (by omega) (by omega)
      (fun j => tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
        (gaussianPartialTerm γ i ι w C_gaussianDominationCombined N j)
        (sigmaMultiplier γ ι i j)) ≤
      ∑ b : {b // b ∈ w.B},
        ENNReal.ofReal
          (C_gaussianDominationCombined *
            Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) *
            aux_gaussianDominationWeight (finTwoNatEnum N)) *
        ENNReal.ofReal
          (C * Real.rpow
            (geometricDelta (aux_augmentedIncreaseParameters γ i ι w b.1 b.2
              (finTwoNatEnum N)) : ℝ)
            (2 - (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 2))) := by
  let m := finTwoNatEnum N
  let cN : ℝ := C_gaussianDominationCombined *
    Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) *
    aux_gaussianDominationWeight m
  let S : {b // b ∈ w.B} → KernelSequence (γ.k + 1) := fun b j =>
    tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
      (gaussianBase γ i ι w b.1 m j) (sigmaMultiplier γ ι i j)
  have hcN : 0 ≤ cN := by
    dsimp [cN]
    apply mul_nonneg
    · apply mul_nonneg
      · unfold C_gaussianDominationCombined
        positivity
      · exact Real.rpow_nonneg (by norm_num) _
    · exact aux_gaussianDominationWeight_nonneg _
  have hS (b : {b // b ∈ w.B}) : MemKernelSequence (γ.k + 1) (S b) := by
    exact gaussianBase_terminal_mem γ i ι w b.1 b.2 m
  have hrewrite :
      (fun j => tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
        (gaussianPartialTerm γ i ι w C_gaussianDominationCombined N j)
        (sigmaMultiplier γ ι i j)) =
      fun j y => ∑ b : {b // b ∈ w.B}, cN * S b j y := by
    funext j y
    simpa [S, cN, m] using congrFun
      (gaussianPartialTerm_tensorSquareExtension_eq_sum
        γ i ι w C_gaussianDominationCombined N j) y
  rw [hrewrite]
  calc
    _ ≤ ∑ b : {b // b ∈ w.B},
        ENNReal.ofReal cN * kernelSequenceSeminorm n (γ.k + 1) (by omega) (by omega)
          (S b) :=
      kernelSequenceSeminorm_fintype_sum_const_mul_le (by omega) (by omega)
        S hS cN hcN
    _ ≤ ∑ b : {b // b ∈ w.B}, ENNReal.ofReal cN *
        ENNReal.ofReal
          (C * Real.rpow
            (geometricDelta (aux_augmentedIncreaseParameters γ i ι w b.1 b.2 m) : ℝ)
            (2 - (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 2))) := by
      apply Finset.sum_le_sum
      intro b _
      gcongr
      exact gaussianBase_IPT_bound hk hkn hC hIPT γ hγ i ι w b.1 b.2 m
    _ = _ := by rfl
end Auto.aux_inductPositiveTerms

-- Prove2me | solution 1 for Auto.aux_mainTwisted_terminal_aggregation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:59:03.668763+00:00
-- url     : https://prove2.me/submissions/5165d9ee-e235-4b2a-9d9f-6962f15e869d

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_0c.hex_3a.Thm_Auto_aux_mainTwisted_pointwise_smoothing_bound
public import Theorems.hex_63.hex_27.Thm_Auto_aux_mainTwisted_four_family_aggregation_main_constant
public import Theorems.hex_90.hex_a2.Thm_Auto_aux_mainTwisted_finset_four_family_square

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology
namespace Auto
theorem _root_.solution {n J : ℕ} (hn : 2 ≤ n)
    (b : windowBasedBumpFunctions)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (t : aux_scaleChain J) (R : ℝ≥0∞)
    (hI : MemLp (aux_indicator (Set.Icc (0 : ℝ) 1)) 2 volume)
    (hphi0 : MemLp (fun x ↦ b.phi0 x) 2 volume)
    (hzero : ∀ k : ℤ, MemLp (windowBasedBumpFunctions.phiZero b k) 2 volume)
    (hone : ∀ k : ℤ, MemLp (windowBasedBumpFunctions.phiOne b k) 2 volume)
    (htwo : ∀ k : ℤ, MemLp (windowBasedBumpFunctions.phiTwo b k) 2 volume)
    (hC0 : 0 ≤ C_mainBumpOne n) (hC1 : 0 ≤ C_mainBumpTwo n)
    (hC2 : 0 ≤ C_leftBump n) (hC3 : 0 ≤ C_leftBumpOne n)
    (h0 : ∑ j : Fin J, (aux_mainTwisted_jumpNorm f t j (fun x ↦ b.phi0 x)) ^ 2 ≤
      ENNReal.ofReal (C_mainBumpOne n) * R)
    (h1 : ∑ j : Fin J,
        (aux_mainTwisted_jumpNorm f t j (windowBasedBumpFunctions.phiZero b (-2)) +
          (aux_mainTwisted_jumpNorm f t j (windowBasedBumpFunctions.phiZero b (-1)) +
            aux_mainTwisted_jumpNorm f t j (windowBasedBumpFunctions.phiZero b 0)) +
          ∑' q : ℕ, aux_mainTwisted_jumpNorm f t j
            (windowBasedBumpFunctions.phiZero b ((q + 1 : ℕ) : ℤ))) ^ 2 ≤
      ENNReal.ofReal (64 * C_mainBumpTwo n) * R)
    (h2 : ∑ j : Fin J,
        (∑' q : ℕ, aux_mainTwisted_jumpNorm f t j
          (windowBasedBumpFunctions.phiOne b (-((q + 1 : ℕ) : ℤ)))) ^ 2 ≤
      ENNReal.ofReal (C_leftBump n) * R)
    (h3 : ∑ j : Fin J,
        (∑' q : ℕ, aux_mainTwisted_jumpNorm f t j
          (windowBasedBumpFunctions.phiTwo b (-((q + 1 : ℕ) : ℤ)))) ^ 2 ≤
      ENNReal.ofReal (64 * C_leftBumpOne n) * R) :
    ∑ j : Fin J,
      (aux_mainTwisted_jumpNorm f t j (aux_indicator (Set.Icc (0 : ℝ) 1))) ^ 2 ≤
      ENNReal.ofReal (C_mainTwistedTheorem n) * R := by
  let a : Fin J → ℝ≥0∞ := fun j ↦ aux_mainTwisted_jumpNorm f t j (fun x ↦ b.phi0 x)
  let z : Fin J → ℝ≥0∞ := fun j ↦
    aux_mainTwisted_jumpNorm f t j (windowBasedBumpFunctions.phiZero b (-2)) +
      (aux_mainTwisted_jumpNorm f t j (windowBasedBumpFunctions.phiZero b (-1)) +
        aux_mainTwisted_jumpNorm f t j (windowBasedBumpFunctions.phiZero b 0)) +
      ∑' q : ℕ, aux_mainTwisted_jumpNorm f t j
        (windowBasedBumpFunctions.phiZero b ((q + 1 : ℕ) : ℤ))
  let o : Fin J → ℝ≥0∞ := fun j ↦ ∑' q : ℕ, aux_mainTwisted_jumpNorm f t j
    (windowBasedBumpFunctions.phiOne b (-((q + 1 : ℕ) : ℤ)))
  let w : Fin J → ℝ≥0∞ := fun j ↦ ∑' q : ℕ, aux_mainTwisted_jumpNorm f t j
    (windowBasedBumpFunctions.phiTwo b (-((q + 1 : ℕ) : ℤ)))
  have hpoint (j : Fin J) :
      aux_mainTwisted_jumpNorm f t j (aux_indicator (Set.Icc (0 : ℝ) 1)) ≤
        a j + z j + o j + w j := by
    dsimp only [a, z, o, w]
    simpa only [add_assoc] using
      aux_mainTwisted_pointwise_smoothing_bound hn b f t j hI hphi0 hzero hone htwo
  have hsum : ∑ j : Fin J,
      (aux_mainTwisted_jumpNorm f t j (aux_indicator (Set.Icc (0 : ℝ) 1))) ^ 2 ≤
      ∑ j : Fin J, (a j + z j + o j + w j) ^ 2 := by
    exact Finset.sum_le_sum fun j _ => pow_le_pow_left' (hpoint j) 2
  have ha : (∑ j : Fin J, a j ^ 2) ≤ ENNReal.ofReal (C_mainBumpOne n) * R := by
    simpa only [a] using h0
  have hz : (∑ j : Fin J, z j ^ 2) ≤ ENNReal.ofReal (64 * C_mainBumpTwo n) * R := by
    simpa only [z] using h1
  have ho : (∑ j : Fin J, o j ^ 2) ≤ ENNReal.ofReal (C_leftBump n) * R := by
    simpa only [o] using h2
  have hw : (∑ j : Fin J, w j ^ 2) ≤ ENNReal.ofReal (64 * C_leftBumpOne n) * R := by
    simpa only [w] using h3
  calc
    ∑ j : Fin J,
        (aux_mainTwisted_jumpNorm f t j (aux_indicator (Set.Icc (0 : ℝ) 1))) ^ 2 ≤
        ∑ j : Fin J, (a j + z j + o j + w j) ^ 2 := hsum
    _ ≤ 4 * ((∑ j : Fin J, a j ^ 2) + (∑ j : Fin J, z j ^ 2) +
        (∑ j : Fin J, o j ^ 2) + (∑ j : Fin J, w j ^ 2)) :=
      aux_mainTwisted_finset_four_family_square Finset.univ a z o w
    _ ≤ ENNReal.ofReal (C_mainTwistedTheorem n) * R :=
      aux_mainTwisted_four_family_aggregation_main_constant hC0 hC1 hC2 hC3 ha hz ho hw
end Auto

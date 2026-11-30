-- Prove2me | Theorems.hex_0c.hex_3a.Thm_Auto_aux_mainTwisted_pointwise_smoothing_bound
-- name    : Auto.aux_mainTwisted_pointwise_smoothing_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:16:20.299416+00:00
-- url     : https://prove2.me/theorems/0c3a03b3-0a88-4269-adcd-bbf6c59269ad
-- title:
--   Auto: aux main Twisted pointwise smoothing bound
-- statement:
--   Pointwise smoothing decomposition for one adjacent pair of scales.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L11839-L11996
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L11839-L11996

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology

theorem Auto.aux_mainTwisted_pointwise_smoothing_bound {n J : ℕ} (hn : 2 ≤ n)
    (b : windowBasedBumpFunctions)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (t : aux_scaleChain J) (j : Fin J)
    (hI : MemLp (aux_indicator (Set.Icc (0 : ℝ) 1)) 2 volume)
    (hphi0 : MemLp (fun x ↦ b.phi0 x) 2 volume)
    (hzero : ∀ k : ℤ, MemLp (windowBasedBumpFunctions.phiZero b k) 2 volume)
    (hone : ∀ k : ℤ, MemLp (windowBasedBumpFunctions.phiOne b k) 2 volume)
    (htwo : ∀ k : ℤ, MemLp (windowBasedBumpFunctions.phiTwo b k) 2 volume) :
    aux_mainTwisted_jumpNorm f t j (aux_indicator (Set.Icc (0 : ℝ) 1)) ≤
      aux_mainTwisted_jumpNorm f t j (fun x ↦ b.phi0 x) +
        (aux_mainTwisted_jumpNorm f t j (windowBasedBumpFunctions.phiZero b (-2)) +
          (aux_mainTwisted_jumpNorm f t j (windowBasedBumpFunctions.phiZero b (-1)) +
            aux_mainTwisted_jumpNorm f t j (windowBasedBumpFunctions.phiZero b 0)) +
          ∑' q : ℕ, aux_mainTwisted_jumpNorm f t j
            (windowBasedBumpFunctions.phiZero b ((q + 1 : ℕ) : ℤ))) +
        ∑' q : ℕ, aux_mainTwisted_jumpNorm f t j
          (windowBasedBumpFunctions.phiOne b (-((q + 1 : ℕ) : ℤ))) +
        ∑' q : ℕ, aux_mainTwisted_jumpNorm f t j
          (windowBasedBumpFunctions.phiTwo b (-((q + 1 : ℕ) : ℤ))) := by sorry

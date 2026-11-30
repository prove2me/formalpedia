-- Prove2me | solution 1 for Auto.aux_mainTwisted_phiOne_memLp_of_thetaTilde_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:53:19.827709+00:00
-- url     : https://prove2.me/submissions/2956f726-3337-4e65-a370-e24a03ceac3c

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_54.hex_cd.Thm_Auto_aux_mainTwisted_oneRescaled_memLp
public import Theorems.hex_e6.hex_ef.Thm_Auto_MemW0_memLp
public import Theorems.hex_10.hex_10.Thm_Auto_thetaTildeSchwartz_apply


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology
namespace Auto
theorem _root_.solution
    (b : windowBasedBumpFunctions) (k : ℤ)
    (heq : windowBasedBumpFunctions.phiOne b k =
      fun x ↦ (2 : ℝ) ^ k * aux_oneRescaled ((2 : ℝ) ^ k)
        (windowBasedBumpFunctions.thetaTilde b) x) :
    MemLp (windowBasedBumpFunctions.phiOne b k) 2 volume := by
  have htheta : MemLp (windowBasedBumpFunctions.thetaTilde b) 2 volume := by
    let p := thetaTildeSchwartz b
    have hp : MemLp (fun x ↦ p x) 2 volume := p.memLp 2
    convert hp using 1
    funext x
    exact (thetaTildeSchwartz_apply b x).symm
  rw [heq]
  have h := (aux_mainTwisted_oneRescaled_memLp htheta
    (by positivity : 0 < (2 : ℝ) ^ k)).const_smul ((2 : ℝ) ^ k)
  convert h using 1
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
end Auto

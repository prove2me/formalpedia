-- Prove2me | solution 1 for Auto.aux_mainTwisted_memLp_of_const_oneRescaled
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:52:32.716137+00:00
-- url     : https://prove2.me/submissions/2830b5ba-ab9e-421f-8ea8-09cab4a6e4a7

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
    {psi chi : ℝ → ℝ} {a lambda : ℝ}
    (hpsi : MemLp psi 2 volume) (ha : a ≠ 0) (hlambda : 0 < lambda)
    (heq : psi = fun x ↦ a * aux_oneRescaled lambda chi x) :
    MemLp chi 2 volume := by
  have hscaled : MemLp (aux_oneRescaled lambda⁻¹ psi) 2 volume :=
    aux_mainTwisted_oneRescaled_memLp hpsi (inv_pos.mpr hlambda)
  have hfun : chi = a⁻¹ • aux_oneRescaled lambda⁻¹ psi := by
    funext x
    rw [heq]
    simp only [Pi.smul_apply, smul_eq_mul, aux_oneRescaled]
    field_simp [ha, hlambda.ne']
  rw [hfun]
  exact hscaled.const_smul _
end Auto

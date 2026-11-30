-- Prove2me | solution 1 for Auto.aux_mainBumpTwo_variationBound_of_oneRescaled
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:33:14.05375+00:00
-- url     : https://prove2.me/submissions/002e80c6-86e2-4a74-8c02-9aa8db285a95

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_11.hex_d1.Thm_Auto_aux_mainBumpTwo_twistedAverageAtScale_oneRescaled

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (lambda : ℝ)
    (hlambda : 0 < lambda) (A : ℝ) (phi : ℝ → ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (hA : aux_variationBound A (aux_oneRescaled lambda phi) f) :
    aux_variationBound A phi f := by
  intro J hJ t
  let t' : aux_scaleChain J := aux_mainBumpTwo_scaleMul lambda⁻¹ (inv_pos.mpr hlambda) t
  have hscale (j : Fin (J + 1)) : t'.1 j * lambda = t.1 j := by
    dsimp [t', aux_mainBumpTwo_scaleMul]
    field_simp [hlambda.ne']
  have hEq : aux_jumpEnergy (aux_oneRescaled lambda phi) f J t' =
      aux_jumpEnergy phi f J t := by
    unfold aux_jumpEnergy twistedJumpEnergy
    apply Finset.sum_congr rfl
    intro j hj
    congr 2
    funext x
    rw [aux_mainBumpTwo_twistedAverageAtScale_oneRescaled phi (fun i y ↦ f i y)
      (t'.1 j.succ) lambda (t'.2.2 j.succ) hlambda,
      aux_mainBumpTwo_twistedAverageAtScale_oneRescaled phi (fun i y ↦ f i y)
        (t'.1 j.castSucc) lambda (t'.2.2 j.castSucc) hlambda,
      hscale j.succ, hscale j.castSucc]
  calc
    aux_jumpEnergy phi f J t = aux_jumpEnergy (aux_oneRescaled lambda phi) f J t' :=
      hEq.symm
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal ((J : ℝ) ^ variationExponent n) :=
      hA J hJ t'
end Auto

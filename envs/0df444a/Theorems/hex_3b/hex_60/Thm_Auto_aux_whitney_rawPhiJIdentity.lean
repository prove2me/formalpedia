-- Prove2me | Theorems.hex_3b.hex_60.Thm_Auto_aux_whitney_rawPhiJIdentity
-- name    : Auto.aux_whitney_rawPhiJIdentity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:00:03.149133+00:00
-- url     : https://prove2.me/theorems/3b60469b-2600-5d3a-b216-b4fddb468c8b
-- title:
--   Auto: aux whitney raw Phi JIdentity
-- statement:
--   The Auto construction uses the aux whitney raw Phi JIdentity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4292-L4327
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4292-L4327

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.aux_whitney_rawPhiJIdentity
    (phi0 phi1 : SchwartzMap ℝ ℝ) (Psi : WhitneyKernelData)
    (psi : SchwartzMap ℝ ℝ)
    (hpsi : ∀ z : ℝ,
      FourierTransform.fourier (fun x : ℝ => (psi x : ℂ)) z ^ 2 =
        2 * (FourierTransform.fourier (fun x : ℝ => (phi0 x : ℂ))
              ((2 : ℝ) ^ (-5 : ℤ) * z) -
          FourierTransform.fourier (fun x : ℝ => (phi1 x : ℂ))
              ((2 : ℝ) ^ (5 : ℤ) * z)) ^ 2 -
          FourierTransform.fourier
            (fun x : EuclideanSpace ℝ (Fin 2) => (Psi.kernel_schwartz x : ℂ))
            (WithLp.toLp 2 ![z, -z]))
    (z : ℝ) :
    aux_fourierReal psi z ^ 2 =
      2 * (aux_fourierReal phi0 ((2 : ℝ) ^ (-5 : ℤ) * z) -
        aux_fourierReal phi1 ((2 : ℝ) ^ (5 : ℤ) * z)) ^ 2 -
        aux_fourierPlane Psi.kernel (z, -z) := by sorry

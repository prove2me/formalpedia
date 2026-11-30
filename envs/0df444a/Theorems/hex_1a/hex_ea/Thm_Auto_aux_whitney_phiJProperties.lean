-- Prove2me | Theorems.hex_1a.hex_ea.Thm_Auto_aux_whitney_phiJProperties
-- name    : Auto.aux_whitney_phiJProperties
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:59:19.236522+00:00
-- url     : https://prove2.me/theorems/1aeae2f2-3fdb-58f2-82d0-bfdfa29a7f9d
-- title:
--   Auto: aux whitney phi JProperties
-- statement:
--   The Auto construction uses the aux whitney phi JProperties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3848-L3914
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3848-L3914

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

theorem Auto.aux_whitney_phiJProperties
    (phi0 phi1 : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    (Psi : WhitneyKernelData) :
    ∃ psi : SchwartzMap ℝ ℝ,
      (∀ xi : ℝ,
        FourierTransform.fourier (fun x : ℝ ↦ (psi x : ℂ)) xi ^ 2 =
          2 * (FourierTransform.fourier (fun x : ℝ ↦ (phi0 x : ℂ))
            ((2 : ℝ) ^ (-5 : ℤ) * xi) -
            FourierTransform.fourier (fun x : ℝ ↦ (phi1 x : ℂ))
              ((2 : ℝ) ^ (5 : ℤ) * xi)) ^ 2 -
            FourierTransform.fourier
              (fun x : EuclideanSpace ℝ (Fin 2) ↦ (Psi.kernel_schwartz x : ℂ))
              (WithLp.toLp 2 ![xi, -xi])) ∧
      (∀ x : ℝ, psi (-x) = psi x) ∧
      Function.support (FourierTransform.fourier (fun x : ℝ ↦ (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 6) ∧
      (∀ m : ℕ, m < 3 → ∀ xi : ℝ,
        ‖iteratedDeriv m
          (FourierTransform.fourier (fun x : ℝ ↦ (psi x : ℂ))) xi‖ ≤
            C_phiJProperties) := by sorry

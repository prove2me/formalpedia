-- Prove2me | Theorems.hex_29.hex_b1.Thm_Auto_aux_fourier_tensor_two_eq
-- name    : Auto.aux_fourier_tensor_two_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:55:44.493869+00:00
-- url     : https://prove2.me/theorems/29b1543b-f77e-57a7-8a8d-a4e0dbdc3ce3
-- title:
--   Auto: aux fourier tensor two eq
-- statement:
--   The Fourier transform of a two-coordinate tensor product factors into the
--   two one-dimensional Fourier transforms.  This exposes the calculation used in
--   the reduction argument without duplicating its Fubini proof.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1183-L1188
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1183-L1188

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u

theorem Auto.aux_fourier_tensor_two_eq (f g : ℝ → ℝ) (xi : EuclideanSpace ℝ (Fin 2)) :
    FourierTransform.fourier (fun u : EuclideanSpace ℝ (Fin 2) =>
      (f (u 0) * g (u 1) : ℂ)) xi =
    FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (xi 0) *
      FourierTransform.fourier (fun x : ℝ => (g x : ℂ)) (xi 1) := by sorry

-- Prove2me | Theorems.hex_33.hex_a1.Thm_Auto_aux_fourier_conj_of_real
-- name    : Auto.aux_fourier_conj_of_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:00:09.012018+00:00
-- url     : https://prove2.me/theorems/33a102ea-0662-43a9-baf8-2c1e427b38ec
-- title:
--   Auto: aux fourier conj of real
-- statement:
--   The Fourier transform of a real-valued function has conjugate symmetry.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L2195-L2219
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L2195-L2219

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

theorem Auto.aux_fourier_conj_of_real (Psi : EuclideanSpace ℝ (Fin 2) → ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    FourierTransform.fourier (fun u => (Psi u : ℂ)) (-w) =
      (starRingEnd ℂ) (FourierTransform.fourier (fun u => (Psi u : ℂ)) w) := by sorry

-- Prove2me | Theorems.hex_1d.hex_35.Thm_Auto_aux_fourier_diagonal_even_of_swap
-- name    : Auto.aux_fourier_diagonal_even_of_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:00:02.644151+00:00
-- url     : https://prove2.me/theorems/1d357589-53a6-56b4-bb46-12a7d1dfeafe
-- title:
--   Auto: aux fourier diagonal even of swap
-- statement:
--   The Auto construction uses the aux fourier diagonal even of swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L2221-L2242
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L2221-L2242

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

theorem Auto.aux_fourier_diagonal_even_of_swap (Psi : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hsym : ∀ u, Psi u = Psi (aux_swapTwoLinearIsometry u)) (xi : ℝ) :
    FourierTransform.fourier (fun u => (Psi u : ℂ)) (WithLp.toLp 2 ![-xi, xi]) =
      FourierTransform.fourier (fun u => (Psi u : ℂ)) (WithLp.toLp 2 ![xi, -xi]) := by sorry

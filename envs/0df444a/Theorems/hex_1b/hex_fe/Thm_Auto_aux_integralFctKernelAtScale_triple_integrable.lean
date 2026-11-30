-- Prove2me | Theorems.hex_1b.hex_fe.Thm_Auto_aux_integralFctKernelAtScale_triple_integrable
-- name    : Auto.aux_integralFctKernelAtScale_triple_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:09:35.374422+00:00
-- url     : https://prove2.me/theorems/1bfefe51-d4c5-5d31-89dc-8f6acc6552fd
-- title:
--   Auto: aux integral Fct Kernel At Scale triple integrable
-- statement:
--   Integrability of the complex scale-integrated tensor used to exchange the
--   Fourier and scale integrals in `integralFct` (Lemma
--   `Auto.integralFct`).
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1572-L1605
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1572-L1605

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

theorem Auto.aux_integralFctKernelAtScale_triple_integrable
    (psi : SchwartzMap ℝ ℝ) (s : ℝ) (hs : 0 < s) :
    Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
      (aux_bf_realRescaled (s * q.1) (fun x => psi x) (q.2 0) *
        aux_bf_realRescaled (s * q.1) (fun x => psi x) (q.2 1) * q.1⁻¹ : ℂ))
      ((volume.restrict (Set.Icc 1 2)).prod volume) := by sorry

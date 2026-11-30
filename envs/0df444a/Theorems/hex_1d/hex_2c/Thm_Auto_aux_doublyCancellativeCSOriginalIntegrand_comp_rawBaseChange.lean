-- Prove2me | Theorems.hex_1d.hex_2c.Thm_Auto_aux_doublyCancellativeCSOriginalIntegrand_comp_rawBaseChange
-- name    : Auto.aux_doublyCancellativeCSOriginalIntegrand_comp_rawBaseChange
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:53.981504+00:00
-- url     : https://prove2.me/theorems/1d2cecb0-fa8d-588a-b088-23601a808f12
-- title:
--   Auto: aux doubly Cancellative CSOriginal Integrand comp raw Base Change
-- statement:
--   Pointwise compatibility of the doubled original integrand with the first raw
--   base-coordinate change in the doubly-cancellative Fubini expansion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8288-L8313
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8288-L8313

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_doublyCancellativeCSOriginalIntegrand_comp_rawBaseChange (k : ℕ)
    (rho : KKernel (k + 1)) (phi : ℝ → ℝ)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    aux_doublyCancellativeCSOriginalIntegrand (k + 1 + 1) (k + 1)
      (by omega) (by omega) rho phi F ∘
        aux_doublyCancellativeCSRawBaseChange k =
      aux_doublyCancellativeCSRawBaseIntegrand k rho phi F := by sorry

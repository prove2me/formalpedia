-- Prove2me | Theorems.hex_21.hex_06.Thm_Auto_aux_doublyCancellativeCSOriginalIntegrand_comp_globalToOriginal
-- name    : Auto.aux_doublyCancellativeCSOriginalIntegrand_comp_globalToOriginal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:44.87992+00:00
-- url     : https://prove2.me/theorems/21062fae-8fe4-41ac-ab7c-917eeb800b0b
-- title:
--   Auto: aux doubly Cancellative CSOriginal Integrand comp global To Original
-- statement:
--   Pointwise compatibility of the doubled global and original raw integrands.
--   It supplies the literal coordinate identity used to transfer the direct
--   integrability certificate into original prism coordinates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7230-L7263
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7230-L7263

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

theorem Auto.aux_doublyCancellativeCSOriginalIntegrand_comp_globalToOriginal
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (rho : KKernel k)
    (phi : ℝ → ℝ) (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    aux_doublyCancellativeCSOriginalIntegrand n k hk hkn rho phi F ∘
      aux_doublyCancellativeCSGlobalToOriginal n k hkn =
    fun p : (((RealVector k × ℝ) × ℝ) × ℝ) × RealVector n =>
      aux_doublyCancellativeCSExpandedKernel k rho phi p.1 *
        ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
          F (prismIndex hk hkn i)
            (aux_prismPullback n k hkn h i p.1.1.1.1 p.1.1.1.2 p.2) := by sorry

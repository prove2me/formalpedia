-- Prove2me | Theorems.hex_07.hex_d9.Thm_Auto_aux_integrable_doublyCancellativeCSExpandedIntegrand
-- name    : Auto.aux_integrable_doublyCancellativeCSExpandedIntegrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:29:33.51136+00:00
-- url     : https://prove2.me/theorems/07d97803-5d92-5089-87c3-34da1a93ca4c
-- title:
--   Auto: aux integrable doubly Cancellative CSExpanded Integrand
-- statement:
--   Auxiliary lemma for Proposition `Auto.doublyCancellativeKernel_memW0`
--   and `doublyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7038-L7133
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7038-L7133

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

theorem Auto.aux_integrable_doublyCancellativeCSExpandedIntegrand
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (rho : KKernel k) (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    Integrable (fun p : (((RealVector k × ℝ) × ℝ) × ℝ) × RealVector n =>
      aux_doublyCancellativeCSExpandedKernel k rho phi p.1 *
        ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
          F (prismIndex hk hkn i)
            (aux_prismPullback n k hkn h i p.1.1.1.1 p.1.1.1.2 p.2)) := by sorry

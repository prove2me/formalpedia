-- Prove2me | Theorems.hex_42.hex_47.Thm_Auto_aux_singlyCancellative_prismForm_expand_base
-- name    : Auto.aux_singlyCancellative_prismForm_expand_base
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:17:37.46595+00:00
-- url     : https://prove2.me/theorems/4247f60c-3fea-5ab7-9cd9-a5d74fc5e444
-- title:
--   Auto: aux singly Cancellative prism Form expand base
-- statement:
--   The raw `(y,t,r,x)` Fubini expansion of the singly-cancellative prism form.
--   This is the exact pre-Cauchy--Schwarz expression in the manuscript and feeds
--   the A² and B² identifications in `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3865-L3879
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3865-L3879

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

theorem Auto.aux_singlyCancellative_prismForm_expand_base
    (n k J : ℕ) (hJ : 1 ≤ J) (hk : 1 ≤ k) (hkn : k ≤ n)
    (rho : Fin J → KKernel k) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j))
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    prismBrascampLiebForm n k hk hkn (singlyCancellativeKernel k J rho phi)
      (fun i x => F i x) =
      ∑ j, ∫ p : (RealVector k × RealVector k) × (ℝ × (ℝ × RealVector (n - k))),
        aux_singlyCancellativeBaseIntegrand n k hk hkn (rho j) (phi j) F p := by sorry

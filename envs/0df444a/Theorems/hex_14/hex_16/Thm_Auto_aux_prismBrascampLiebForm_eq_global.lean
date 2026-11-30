-- Prove2me | Theorems.hex_14.hex_16.Thm_Auto_aux_prismBrascampLiebForm_eq_global
-- name    : Auto.aux_prismBrascampLiebForm_eq_global
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:24.391125+00:00
-- url     : https://prove2.me/theorems/14163b8d-6736-5818-9288-3f04a177c0d6
-- title:
--   Auto: aux prism Brascamp Lieb Form eq global
-- statement:
--   Auxiliary global-coordinate expression for the prism form.  It is the
--   Fubini/change-of-variables step used immediately in the cancellative
--   Cauchy--Schwarz argument: the kernel arguments become the independent
--   coordinates `(u,s)`, while each function factor becomes its prism pullback.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2727-L2795
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2727-L2795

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

theorem Auto.aux_prismBrascampLiebForm_eq_global (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (K : KKernel k) (hK : MemW0 K)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    prismBrascampLiebForm n k hk hkn K (fun i x => F i x) =
      ∫ u : RealVector k, ∫ w : ℝ × RealVector n,
        K (u, w.1) * ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
          F (prismIndex hk hkn i) (aux_prismPullback n k hkn h i u w.1 w.2) := by sorry

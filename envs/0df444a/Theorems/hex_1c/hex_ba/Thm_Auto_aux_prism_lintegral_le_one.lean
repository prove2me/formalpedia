-- Prove2me | Theorems.hex_1c.hex_ba.Thm_Auto_aux_prism_lintegral_le_one
-- name    : Auto.aux_prism_lintegral_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:16:42.04469+00:00
-- url     : https://prove2.me/theorems/1cba38ea-5277-4583-9ab7-9c490bf0ba14
-- title:
--   Auto: aux prism lintegral le one
-- statement:
--   Auxiliary normalized prism estimate.  It is the finite Hölder step in the
--   proof of the prism Brascamp--Lieb inequality, after all prism factors have
--   been pulled back by their measure-preserving affine maps.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2802-L2848
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2802-L2848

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

theorem Auto.aux_prism_lintegral_le_one (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) (hF : F ∈ normalizedFunctionTuples n)
    (u : RealVector k) (s : ℝ) :
    ∫⁻ z : RealVector n, ∏ hi : (Fin k → Fin 2) × Fin (n - k + 1),
      ‖F (prismIndex hk hkn hi.2)
        (aux_prismPullback n k hkn hi.1 hi.2 u s z)‖ₑ ∂volume ≤ 1 := by sorry

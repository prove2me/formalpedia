-- Prove2me | Theorems.hex_20.hex_27.Thm_Auto_aux_prism_one_rankOne_nonnegative
-- name    : Auto.aux_prism_one_rankOne_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:25:32.20527+00:00
-- url     : https://prove2.me/theorems/20270110-1b1f-5f8e-a94d-69e64fa89a52
-- title:
--   Auto: aux prism one rank One nonnegative
-- statement:
--   Auxiliary for Proposition `Auto.positivityM_memW0`, formalized as
--    `positivityM_nonnegative`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2034-L2097
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2034-L2097

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_prism_one_rankOne_nonnegative
    (n : ℕ) (hn : 1 ≤ n) (c : ℝ) (hc : 0 ≤ c) (phi : ℝ → ℝ)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (K : KKernel 1) (hKmem : MemW0 K)
    (hK : ∀ u : RealVector 1 × ℝ,
      K u = c * phi (u.1 0 + u.2) * phi u.2) :
    0 ≤ prismBrascampLiebForm n 1 (by omega) hn K (fun i x => F i x) := by sorry

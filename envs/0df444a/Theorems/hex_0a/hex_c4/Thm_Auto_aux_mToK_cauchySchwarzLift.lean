-- Prove2me | Theorems.hex_0a.hex_c4.Thm_Auto_aux_mToK_cauchySchwarzLift
-- name    : Auto.aux_mToK_cauchySchwarzLift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:35:25.012757+00:00
-- url     : https://prove2.me/theorems/0ac49824-c43c-50dc-ba38-31078eed19d9
-- title:
--   Auto: aux m To K cauchy Schwarz Lift
-- statement:
--   Auxiliary for Proposition `Auto.cauchySchwarzKernel_memW0`, formalized as
--   `cauchySchwarzAtK_bound`.  It identifies the M-to-K image of the
--   Cauchy--Schwarz lift in every positive dimension.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2759-L2769
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2759-L2769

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

theorem Auto.aux_mToK_cauchySchwarzLift
    (k J : ℕ) (hk : 1 ≤ k) (rho : Fin J → MKernel k) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j)) :
    mToK (k + 1) (by omega) (cauchySchwarzLift rho phi) =
      singlyCancellativeLift k J
        (fun j => mToK k hk (fun y => |rho j y|)) phi := by sorry

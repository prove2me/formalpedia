-- Prove2me | Theorems.hex_3a.hex_3e.Thm_FD1D_V5_Dynamics_actualStep_location_of_ne
-- name    : FD1D.V5.Dynamics.actualStep_location_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:52:17.799049+00:00
-- url     : https://prove2.me/theorems/3a3e29ee-3753-4cc6-a937-9ef3e9fffcc0
-- title:
--   Dynamics: actual Step location of ne
-- statement:
--   The Dynamics construction uses the actual Step location of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Process.lean#L94-L99
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Process.lean#L94-L99

import Definitions.hex_13.hex_0a.Def_FD1D_V5_SquaredCost
import Definitions.hex_2b.hex_4d.Def_FD1D_UniformArrival
import Definitions.hex_1c.hex_53.Def_FD1D_Realization
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5 FD1D.V5.Dynamics
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.actualStep_location_of_ne
    (a : ℝ) (C : SupplyConfiguration L m) (fallback : Fin m)
    (u v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) (j : Fin m)
    (hj : j ≠ selectedSupplyLabel a C fallback u) :
    (actualStep a C fallback u v hv).location j = C.location j := by sorry

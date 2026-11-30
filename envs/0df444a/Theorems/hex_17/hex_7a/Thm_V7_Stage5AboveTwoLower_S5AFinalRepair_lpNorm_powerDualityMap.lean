-- Prove2me | Theorems.hex_17.hex_7a.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_lpNorm_powerDualityMap
-- name    : V7.Stage5AboveTwoLower.S5AFinalRepair.lpNorm_powerDualityMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:27:47.626902+00:00
-- url     : https://prove2.me/theorems/177ae528-f593-5000-a6a0-882650283d12
-- title:
--   S5 AFinal Repair: lp Norm power Duality Map
-- statement:
--   Dependency-pure copy of the exact dual norm calculation for the power
--   duality map.  This uses only the shared Stage-2 geometry, not an obsolete
--   above-two trial or machine.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AFinalRepair/OriginFrechet.lean#L16-L36
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AFinalRepair/OriginFrechet.lean#L16-L36

import Definitions.hex_09.hex_e3.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelAmbientHessian
import Definitions.hex_5e.hex_3f.Def_O3_Stage2RouteB
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Mathlib.Analysis.InnerProductSpace.NormPow
import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
set_option autoImplicit true
open scoped BigOperators
open Asymptotics
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AFinalRepair
open S5ARepair

theorem V7.Stage5AboveTwoLower.S5AFinalRepair.lpNorm_powerDualityMap {r : ℝ} (hr : 1 < r) {d : ℕ} (x : Point d) :
    O3.lpNorm (O3.conjugateExponent r) (O3.powerDualityMap r x) =
      O3.lpNorm r x ^ (r - 1) := by sorry

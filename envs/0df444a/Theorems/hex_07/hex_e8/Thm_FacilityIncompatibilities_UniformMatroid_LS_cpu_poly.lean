-- Prove2me | Theorems.hex_07.hex_e8.Thm_FacilityIncompatibilities_UniformMatroid_LS_cpu_poly
-- name    : FacilityIncompatibilities.UniformMatroid.LS.cpu_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:42:07.883276+00:00
-- url     : https://prove2.me/theorems/07e87d7e-0efa-5b41-b0a9-0fff0f07705e
-- title:
--   The local-search CPU runs in polynomial time
-- statement:
--   The CPU `cpu a b Kc` of the local-search oracle machine is a polynomial-time computable function on bit strings.
-- source:
--   Wu–Friggstad, Facility Location with Customer Incompatibilities (STOC 2027 submission #664), Theorem 3 (printed p.4) and §2–3; polynomial running time

import Definitions.hex_8c.hex_83.Def_FacilityIncompatibilities_UniformMatroid_LSCpu
import Definitions.hex_c3.hex_10.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime
set_option autoImplicit false

open Turing.MultiTapeTM

namespace FacilityIncompatibilities.UniformMatroid.LS

theorem cpu_poly (a b Kc : ℕ) : ComputableInPolyTime (cpu a b Kc) encBits encBits := by sorry

end FacilityIncompatibilities.UniformMatroid.LS

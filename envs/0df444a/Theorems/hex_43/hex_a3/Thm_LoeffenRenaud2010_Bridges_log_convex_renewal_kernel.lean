-- Prove2me | Theorems.hex_43.hex_a3.Thm_LoeffenRenaud2010_Bridges_log_convex_renewal_kernel
-- name    : LoeffenRenaud2010.Bridges.log_convex_renewal_kernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T08:28:05.261489+00:00
-- url     : https://prove2.me/theorems/43a38de1-da7e-5b0a-9e2e-fcfd6176c1e6
-- title:
--   Log-convexity survives adding discount and dividing by positive drift
-- statement:
--   The map t to log(q + exp t) is increasing and convex for nonnegative q. Compose it with the log tail, then subtract the logarithm of the positive drift; handle the zero tail separately.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

open Set
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.log_convex_renewal_kernel (f : ℝ → ℝ) (q c : ℝ) (hq : 0 ≤ q) (hc : 0 < c)
    (hf : LoeffenRenaud2010.LogConvex f) :
    LoeffenRenaud2010.LogConvex (fun x => (q + f x) / c) := by
  sorry

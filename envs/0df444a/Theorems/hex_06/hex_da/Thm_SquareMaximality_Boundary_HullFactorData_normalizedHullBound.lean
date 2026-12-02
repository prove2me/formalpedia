-- Prove2me | Theorems.hex_06.hex_da.Thm_SquareMaximality_Boundary_HullFactorData_normalizedHullBound
-- name    : SquareMaximality.Boundary.HullFactorData.normalizedHullBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:15:39.428449+00:00
-- url     : https://prove2.me/theorems/06dae53b-0543-5712-8b44-b9f7639ea70e
-- title:
--   Hull Factor Data: normalized Hull Bound
-- statement:
--   Boundary and interior exponential factors assemble to the normalized hull
--   inequality.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Assembly.lean#L114-L130
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Assembly.lean#L114-L130

import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_35.hex_53.Def_SquareMaximality_Boundary_Assembly
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SquareMaximality.Boundary.HullFactorData
variable {κ : ℝ} {S : Finset Point} {r s : ℕ}

theorem SquareMaximality.Boundary.HullFactorData.normalizedHullBound (d : HullFactorData κ S r s) :
    Real.log (tau S : ℝ) - Real.log (tauRect r s : ℝ) ≤
      -κ * ((rectangle 0 0 r s \ S).card : ℝ) := by sorry

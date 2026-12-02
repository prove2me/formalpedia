-- Prove2me | Theorems.hex_41.hex_ba.Thm_SquareMaximality_Boundary_HullFactorData_vacancy_card
-- name    : SquareMaximality.Boundary.HullFactorData.vacancy_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:15:38.782142+00:00
-- url     : https://prove2.me/theorems/41bab85c-5c24-5c0e-afe4-ae0d93070937
-- title:
--   Hull Factor Data: vacancy card
-- statement:
--   The component hypotheses imply the exact vacancy-cardinality partition,
--   including the case of zero interior components.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Assembly.lean#L106-L110
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Assembly.lean#L106-L110

import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_35.hex_53.Def_SquareMaximality_Boundary_Assembly
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SquareMaximality.Boundary.HullFactorData
variable {κ : ℝ} {S : Finset Point} {r s : ℕ}

theorem SquareMaximality.Boundary.HullFactorData.vacancy_card (d : HullFactorData κ S r s) :
    (rectangle 0 0 r s \ S).card =
      d.boundary.card + ∑ i, (d.interior i).card := by sorry

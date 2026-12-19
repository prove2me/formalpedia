-- Prove2me | Theorems.hex_1b.hex_45.Thm_DecompCommonAgency_proposition_6
-- name    : DecompCommonAgency.proposition_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:42.204973+00:00
-- url     : https://prove2.me/theorems/1b45f729-b300-52a4-9dea-5d9cf4010cd0
-- title:
--   Proposition 6 -- bilateral no compromise (corrected: feasible ideal schedules)
-- statement:
--   If the two ideal outcomes sum to the type, the two no-compromise ranges form an induced profile, provided both displayed schedules are feasible menus.
--   Differences from the source:
--   - correction: ideal schedules are used without outcome-set membership -> Lean assumes both schedules are feasible; reason: otherwise the displayed ranges are not menus.
-- source:
--   arXiv:2604.23971v1, Proposition 6, p. 18 (PDF 20)

import Definitions.hex_48.hex_4f.Def_DecompCommonAgency_Model
import Definitions.hex_0c.hex_39.Def_DecompCommonAgency_StaticPayoff
import Definitions.hex_50.hex_b2.Def_DecompCommonAgency_HasRightDerivAt
import Definitions.hex_dd.hex_b3.Def_DecompCommonAgency_otherPrincipal
import Definitions.hex_ea.hex_c8.Def_DecompCommonAgency_Bundle
import Definitions.hex_3e.hex_d4.Def_DecompCommonAgency_GeneralModel

namespace DecompCommonAgency

open MeasureTheory Set Filter Topology
open scoped BigOperators

universe uι uT uO uX uJ

theorem proposition_6 (D : DelegationModel)
    (hfeasible : ∀ i t, t ∈ Icc D.lower D.upper → D.ideal i t ∈ D.outcomeSet i)
    (hsum : ∀ t ∈ Icc D.lower D.upper, D.ideal 0 t + D.ideal 1 t = t) :
    IsDelegationInduced D (fun i => D.ideal i '' Icc D.lower D.upper) := by sorry

end DecompCommonAgency

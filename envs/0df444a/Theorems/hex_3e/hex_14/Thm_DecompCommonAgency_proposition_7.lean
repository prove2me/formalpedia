-- Prove2me | Theorems.hex_3e.hex_14.Thm_DecompCommonAgency_proposition_7
-- name    : DecompCommonAgency.proposition_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:51.87049+00:00
-- url     : https://prove2.me/theorems/3e14aa82-c3a1-5677-be09-465f73901192
-- title:
--   Proposition 7 -- piecewise delegation regimes
-- statement:
--   For every number of regimes and every ordered partition satisfying the monotonicity, jump, feasibility, and endpoint conditions, the piecewise menu profile is induced.
--   Differences from the source:
--   - reading: the text layer loses superscripts and obscures the last menu interval -> superscripts are regime indices and the last menu interval contains the upper endpoint, while every monotonicity/right-continuity domain remains half-open as printed; reason: confirmed from the PDF image and required by the endpoint condition.
-- source:
--   arXiv:2604.23971v1, Proposition 7, p. 19 (PDF 21)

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

theorem proposition_7 (D : DelegationModel) (K : ℕ)
    (cut : Fin (K + 2) → ℝ) (regime : Fin (K + 1) → ℝ) (κ : ℝ)
    (hkappa : IsKappa D 1 κ)
    (hregime : IsRegimeData D K cut regime)
    (hmono : ∀ x : Fin (K + 1),
      let S := Ico (cut x.castSucc) (cut x.succ)
      RightContinuousOn (delegationMultiplier D κ (regime x) 1) S ∧
      MonotoneOn (delegationMultiplier D κ (regime x) 1) S)
    (hjumps : ∀ x : Fin K, ∃ L,
      Tendsto (delegationMultiplier D κ (regime x.castSucc) 1)
        (𝓝[<] cut x.succ.castSucc) (𝓝 L) ∧
      L ≤ delegationMultiplier D κ (regime x.succ) 1 (cut x.succ.castSucc))
    (hboundary : D.lower - regime 0 - D.ideal 1 D.lower = 0 ∧
      D.upper - regime ⟨K, by omega⟩ - D.ideal 1 D.upper ≤ 0) :
    IsDelegationInduced D (fun i =>
      if i = 0 then regimeMenu regime else piecewiseDelegationMenu D K cut regime) := by sorry

end DecompCommonAgency

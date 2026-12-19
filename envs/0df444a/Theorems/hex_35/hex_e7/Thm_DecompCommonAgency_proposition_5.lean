-- Prove2me | Theorems.hex_35.hex_e7.Thm_DecompCommonAgency_proposition_5
-- name    : DecompCommonAgency.proposition_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:11.083074+00:00
-- url     : https://prove2.me/theorems/35e7e1a9-1c79-5a5d-8231-e0ea032ae188
-- title:
--   Proposition 5 -- full delegation and no compromise (corrected: feasible ideal schedule)
-- statement:
--   Under type-independent peakedness, the full-delegation and no-compromise conditions each produce the stated induced menu profile.
--   Differences from the source:
--   - correction: the displays use the constant own ideal and every rival ideal point without requiring them to lie in the corresponding outcome sets -> Lean assumes the displayed own ideal and rival ideal schedule are feasible; reason: otherwise the displayed sets are not menus in `O_i` and `O_{-i}`.
--   - encoding: the ideal schedule is integrated without a domain guard -> interval integrability is explicit; reason: prevents Lean's non-integrable interval integral from becoming zero.
-- source:
--   arXiv:2604.23971v1, Proposition 5, p. 17 (PDF 19)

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

theorem proposition_5 (D : DelegationModel) (i : Fin 2) (oi κ : ℝ)
    (htip : TypeIndependentPeaked D i oi)
    (hoi : oi ∈ D.outcomeSet i)
    (hkappa : IsKappa D (otherPrincipal i) κ) :
    (((∀ t ∈ Icc D.lower D.upper, t - oi ∈ D.outcomeSet (otherPrincipal i)) ∧
      RightContinuousOn (delegationMultiplier D κ oi (otherPrincipal i))
        (Ico D.lower D.upper) ∧
      MonotoneOn (delegationMultiplier D κ oi (otherPrincipal i))
        (Ico D.lower D.upper) ∧
      D.lower - oi = D.ideal (otherPrincipal i) D.lower ∧
      D.upper - oi - D.ideal (otherPrincipal i) D.upper ≤ 0) →
      IsDelegationInduced D
        (twoMenus i {oi} ((fun t => t - oi) '' Icc D.lower D.upper))) ∧
    (((∀ t ∈ Icc D.lower D.upper,
        D.ideal (otherPrincipal i) t ∈ D.outcomeSet (otherPrincipal i)) ∧
      IntervalIntegrable (fun s => D.ideal (otherPrincipal i) s) volume D.lower D.upper ∧
      (∀ t ∈ Icc D.lower D.upper,
        (t - oi) * D.ideal (otherPrincipal i) t -
            (D.ideal (otherPrincipal i) t) ^ 2 / 2 +
            (D.ideal (otherPrincipal i) D.lower) ^ 2 / 2 -
            (D.lower - oi) * D.ideal (otherPrincipal i) D.lower =
          ∫ s in D.lower..t, D.ideal (otherPrincipal i) s)) →
      IsDelegationInduced D
        (twoMenus i {oi}
          (D.ideal (otherPrincipal i) '' Icc D.lower D.upper))) := by sorry

end DecompCommonAgency

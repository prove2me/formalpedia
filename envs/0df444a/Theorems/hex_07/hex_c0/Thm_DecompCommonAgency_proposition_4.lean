-- Prove2me | Theorems.hex_07.hex_c0.Thm_DecompCommonAgency_proposition_4
-- name    : DecompCommonAgency.proposition_4
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:43.075257+00:00
-- url     : https://prove2.me/theorems/07c0c40e-f363-5611-a5fe-eb1c296f3aae
-- title:
--   Proposition 4 -- intrinsic and delegated outside options
-- statement:
--   Both conclusions hold: solutions of `(P2-I)` with `(UPR-I)` induce intrinsic PBE, and solutions of `(P2-D)` with `(UPR-D)` induce delegated PBE.
--   Differences from the source:
--   - encoding: deletion of quit from ranges -> an explicit nonempty non-quit range witness; reason: a Lean menu is nonempty and the source's maxima must be attained.
--   - generalization: the setup assumes the agent utility is continuously differentiable in type -> Lean permits arbitrary type-dependent utility; reason: Proposition 4 uses only pointwise utility comparisons, so every source instance specializes.
-- source:
--   arXiv:2604.23971v1, Proposition 4, p. 15 (PDF 17)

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

theorem proposition_4 {ι : Type uι} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    [TopologicalSpace (Option (OutcomeProfile ι O))]
    [MeasurableSpace (Option (OutcomeProfile ι O))]
    (m : Model ι T O) (u : StaticPayoff ι O)
    (hstatic : ∀ i oi t, m.principalUtility i oi t = u i oi) :
    (∀ (φ : (i : ι) → IntrinsicMechanism T (O i))
        (h : NonQuitRangesNonempty φ),
      (∀ i, P2IOptimal m u i (intrinsicRangeProfile φ h) (φ i)) →
      UPRI m u φ h →
      ∃ σ : IntrinsicAgentStrategy ι T O,
        IsIntrinsicPBE m u (intrinsicRangeProfile φ h) σ) ∧
    (∀ (outside : (i : ι) → O i) (φ : (i : ι) → T → O i),
      (∀ i, P2DOptimal m outside i (rangeProfile m.type_nonempty φ) (φ i)) →
      UPRD m outside φ →
      ∃ σ : AgentStrategy ι T O,
        IsDelegatedPBE m outside (rangeProfile m.type_nonempty φ) σ) := by sorry

end DecompCommonAgency

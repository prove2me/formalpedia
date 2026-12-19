-- Prove2me | Theorems.hex_2a.hex_52.Thm_DecompCommonAgency_proposition_12
-- name    : DecompCommonAgency.proposition_12
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:27.100993+00:00
-- url     : https://prove2.me/theorems/2a524f2b-dc38-51dd-b00d-9c2779be1c4c
-- title:
--   Proposition 12 -- extended decomposition yields a PBE
-- statement:
--   Pure agent behavior satisfying Condition 1 and IIA-1, together with mutually optimal incentive-compatible extended mechanisms `T x O_{-i} -> O_i`, yields a PBE whose menus are their full ranges.
--   Differences from the source:
--   - encoding: expectations and ranges are informal -> integrability and nonempty rival-profile witnesses are explicit; reason: prevents vacuity and constructs nonempty menus.
--   - generalization: the setup assumes the agent utility is continuously differentiable in type -> Lean permits arbitrary type-dependent utility; reason: Proposition 12 uses only pointwise utility comparisons, so every source instance specializes.
-- source:
--   arXiv:2604.23971v1, Proposition 12, p. 27 (PDF 29)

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

theorem proposition_12 {ι : Type uι} [DecidableEq ι] [Fintype ι] [Nonempty ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    [(i : ι) → Nonempty (RivalProfile O i)]
    (G : GeneralModel ι T O) (σ : AgentStrategy ι T O)
    (φstar : (i : ι) → ExtendedMechanism T O i)
    (hpure : IsPureAgentStrategy σ) (hoptimal : GeneralAgentOptimal G σ)
    (hiia : IIA1 σ)
    (hprogram : ∀ i,
      ExtendedIC G (fun j => extendedRangeMenu G.type_nonempty inferInstance (φstar j)) i (φstar i) ∧
      GeneralPayoffIntegrable G σ (fun j => extendedRangeMenu G.type_nonempty inferInstance (φstar j)) i ∧
      ∀ ψ : ExtendedMechanism T O i,
        ExtendedIC G (fun j => extendedRangeMenu G.type_nonempty inferInstance (φstar j)) i ψ →
        GeneralPayoffIntegrable G σ
          (replaceMenu (fun j => extendedRangeMenu G.type_nonempty inferInstance (φstar j)) i
            (extendedRangeMenu G.type_nonempty inferInstance ψ)) i →
        generalValue G σ
            (replaceMenu (fun j => extendedRangeMenu G.type_nonempty inferInstance (φstar j)) i
              (extendedRangeMenu G.type_nonempty inferInstance ψ)) i ≤
          generalValue G σ (fun j => extendedRangeMenu G.type_nonempty inferInstance (φstar j)) i) :
    IsGeneralPBE G (fun i => extendedRangeMenu G.type_nonempty inferInstance (φstar i)) σ := by sorry

end DecompCommonAgency

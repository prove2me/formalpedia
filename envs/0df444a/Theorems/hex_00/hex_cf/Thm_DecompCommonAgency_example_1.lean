-- Prove2me | Theorems.hex_00.hex_cf.Thm_DecompCommonAgency_example_1
-- name    : DecompCommonAgency.example_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:43.037554+00:00
-- url     : https://prove2.me/theorems/00cfb648-5ad2-54af-9642-f2af50cf4364
-- title:
--   Example 1 -- P1 without UPR or equilibrium
-- statement:
--   The displayed two-principal, two-type example solves both decomposition programs for every prior, fails `(UPR)` for every prior, and has no induced PBE when the first type has probability strictly above `4/5`.
--   Differences from the source: none.
-- source:
--   arXiv:2604.23971v1, Example 1, pp. 9--10 (PDF 11--12)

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

def exampleAgentUtility (o : Fin 2 → Fin 2) (t : Fin 2) : ℝ :=
  if t = 0 then
    if o 0 = o 1 then (if o 0 = 0 then 5 else 0) else 10
  else if o 0 = 1 ∧ o 1 = 1 then 10 else 0

def examplePrincipalUtility (i : Fin 2) (oi : Fin 2) (t : Fin 2) : ℝ :=
  if t = 0 then if oi = 0 then 5 else 0 else if oi = 1 then 10 else 0

def exampleMechanism (i : Fin 2) (t : Fin 2) : Fin 2 := t

noncomputable def exampleModel (prior : Measure (Fin 2)) [IsProbabilityMeasure prior] :
    Model (Fin 2) (Fin 2) (fun _ => Fin 2) where
  prior := prior
  prior_probability := inferInstance
  type_nonempty := inferInstance
  type_compact := isCompact_univ
  outcome_nonempty := fun _ => inferInstance
  outcome_compact := fun _ => isCompact_univ
  agentUtility := exampleAgentUtility
  principalUtility := examplePrincipalUtility

/-- Example 1, arXiv:2604.23971v1, pp. 9--10 (PDF 11--12): all three claims,
including the strict `4/5` threshold. -/
theorem example_1 :
    (∀ (prior : Measure (Fin 2)) [IsProbabilityMeasure prior],
      MutuallyP1Optimal (exampleModel prior) exampleMechanism) ∧
    (∀ (prior : Measure (Fin 2)) [IsProbabilityMeasure prior],
      ¬ UPR (exampleModel prior) exampleMechanism) ∧
    (∀ (prior : Measure (Fin 2)) [IsProbabilityMeasure prior],
      (4 : ℝ) / 5 < (prior {0}).toReal →
      ¬ ∃ σ : AgentStrategy (Fin 2) (Fin 2) (fun _ => Fin 2),
        IsPBE (exampleModel prior)
          (rangeProfile (exampleModel prior).type_nonempty exampleMechanism) σ) := by sorry

end DecompCommonAgency

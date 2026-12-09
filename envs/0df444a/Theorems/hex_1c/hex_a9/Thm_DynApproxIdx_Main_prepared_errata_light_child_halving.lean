-- Prove2me | Theorems.hex_1c.hex_a9.Thm_DynApproxIdx_Main_prepared_errata_light_child_halving
-- name    : DynApproxIdx.Main.prepared_errata_light_child_halving
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:50:44.539257+00:00
-- url     : https://prove2.me/theorems/1ca9d708-94cc-5fb4-a4c8-effc2b2cc3a3
-- title:
--   Every precomputed unchanged-budget child is a light dictionary
-- statement:
--   Every unchanged-budget child the offline builder enumerates contains at most half the original dictionary entries. For every nonempty such child there is a concrete query for which the forward edit search takes exactly that child. The result holds for the full static edit and Hamming families, including dictionaries no given workload happened to query.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, construction and space.

import Definitions.hex_58.hex_d7.Def_DynApproxIdx_Main_PreparedLightChildren

namespace DynApproxIdx.Main
open DynApproxIdx.Main.WeightedGroups DynApproxIdx.Main.GroupRouting DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.BatchedErrata DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.StaticCatalogs DynApproxIdx.Main.MajorityReference DynApproxIdx.Main.PreparedLightChildren

theorem prepared_errata_light_child_halving (substitutions : Bool) (xs : List Entry) :
    let r := heavy (xs.map Prod.snd)
    ∀ ys∈(familyFor substitutions r xs).child,
      2*ys.length ≤ xs.length ∧ (ys≠[] → ∃ p q, Call.same q ys∈batch r p xs) := by sorry
end DynApproxIdx.Main

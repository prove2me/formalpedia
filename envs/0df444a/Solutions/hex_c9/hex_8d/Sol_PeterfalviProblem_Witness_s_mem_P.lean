-- Prove2me | solution 1 for PeterfalviProblem.Witness.s_mem_P
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:47:11.152235+00:00
-- url     : https://prove2.me/submissions/aa6e2745-d283-468c-92a6-2dd3900c4bf4

import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_10.hex_42.Def_PeterfalviProblem_Basic_Witness

set_option autoImplicit false
open PeterfalviProblem
open scoped Pointwise
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open PeterfalviProblem.Witness
namespace PeterfalviProblem.Witness
theorem _root_.solution (data : Witness p q G) : data.s ∈ data.P := by
  rw [← data.sigma_P_eq_P]
  exact ⟨primeLineGenerator p q, ⟨Multiplicative.ofAdd 1, rfl⟩, rfl⟩
end PeterfalviProblem.Witness

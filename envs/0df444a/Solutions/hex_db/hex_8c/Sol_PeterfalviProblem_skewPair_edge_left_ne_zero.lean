-- Prove2me | solution 1 for PeterfalviProblem.skewPair_edge_left_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:36:10.02426+00:00
-- url     : https://prove2.me/submissions/537e9a77-4615-46fa-bb62-7e460b8b14da

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
import Theorems.hex_db.hex_52.Thm_PeterfalviProblem_Paley_pow_injective_of_cube


set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution {e : ℕ}
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    {p₀ r₀ : normOneUnits p q} (hne : normOneVal p₀ ≠ normOneVal r₀) :
    normOneVal r₀ ^ e - normOneVal p₀ ^ e ≠ 0 := by
  intro h0
  exact hne (Paley.pow_injective_of_cube hcube (sub_eq_zero.mp h0)).symm
end PeterfalviProblem

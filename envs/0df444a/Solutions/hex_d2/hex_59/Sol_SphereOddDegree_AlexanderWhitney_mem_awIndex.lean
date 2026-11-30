-- Prove2me | solution 1 for SphereOddDegree.AlexanderWhitney.mem_awIndex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:06:38.433838+00:00
-- url     : https://prove2.me/submissions/a3cd863b-7e10-499f-b4ee-5e4cfda8e850

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney

set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney
namespace SphereOddDegree.AlexanderWhitney
theorem _root_.solution {n : ℕ} {pq : ℕ × ℕ} : pq ∈ awIndex n ↔ pq.1 + pq.2 = n :=
  Finset.mem_antidiagonal
end SphereOddDegree.AlexanderWhitney

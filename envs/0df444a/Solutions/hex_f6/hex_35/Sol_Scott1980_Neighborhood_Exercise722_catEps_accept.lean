-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise722.catEps_accept
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:18:44.597272+00:00
-- url     : https://prove2.me/submissions/05322fcc-9d3c-444c-8fb1-b18982f3520d

import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Mathlib.Computability.EpsilonNFA
import Definitions.hex_97.hex_77.Def_Scott1980_Neighborhood_Exercise722Cat

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set
variable {σ₁ σ₂ : Type}
variable (M₁ : NFA Bool σ₁) (M₂ : NFA Bool σ₂)
namespace Scott1980.Neighborhood.Exercise722
theorem _root_.solution : (catEps M₁ M₂).accept = inr '' M₂.accept := rfl
end Scott1980.Neighborhood.Exercise722

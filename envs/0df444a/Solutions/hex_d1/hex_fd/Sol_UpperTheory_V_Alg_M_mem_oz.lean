-- Prove2me | solution 1 for UpperTheory.V.Alg.M.mem_oz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:26:51.178821+00:00
-- url     : https://prove2.me/submissions/1b480378-1991-4bb8-bd7a-4fee9848e171

import Definitions.hex_ea.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_OrbitVanishingLocal
import Definitions.hex_bd.hex_2d.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_UZGen
import Definitions.hex_dc.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ToDegInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Formalism.MainNotions.V.Pf.V2.Calc
open UpperTheory UpperTheory.V UpperTheory.V.Alg UpperTheory.V.Alg.M
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] (𝒜 : ℤ → Submodule O A) [GradedAlgebra 𝒜]
namespace UpperTheory.V.Alg.M
theorem _root_.solution {j : ℤ} {f : A} : f ∈ oz 𝒜 j ↔ f ∈ 𝒜 j := Iff.rfl
end UpperTheory.V.Alg.M

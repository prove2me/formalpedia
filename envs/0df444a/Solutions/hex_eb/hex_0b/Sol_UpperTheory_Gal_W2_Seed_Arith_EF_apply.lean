-- Prove2me | solution 1 for UpperTheory.Gal.W2.Seed.Arith.EF_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:50:52.666309+00:00
-- url     : https://prove2.me/submissions/4e1a4ef0-d889-457a-a1f6-87ba46a1b704

import Mathlib
import Definitions.hex_d1.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGDatumOneOneOne
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_77.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CompactBIffCompact
import Definitions.hex_3a.hex_17.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_DatumToG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.LKTrip GlobalTheory.LKGeo
open scoped TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.W2 UpperTheory.Gal.W2.Seed
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open UpperTheory.Gal.W2.Seed.Arith
variable (A : Arith E)
namespace UpperTheory.Gal.W2.Seed.Arith
theorem _root_.solution (n : ℕ) (x y : Fin n → 𝓞 E) : A.EF n x y = A.trd (∑ i, A.hd n i * x i * A.bar (y i)) := rfl
end UpperTheory.Gal.W2.Seed.Arith

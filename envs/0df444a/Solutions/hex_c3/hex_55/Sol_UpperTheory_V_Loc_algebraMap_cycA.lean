-- Prove2me | solution 1 for UpperTheory.V.Loc.algebraMap_cycA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:19:47.964627+00:00
-- url     : https://prove2.me/submissions/ed5d2092-bfad-4686-a62a-db9c625b8f6c

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Loc
open Formalism.BasicNotions Formalism.BasicNotions.Loc UpperTheory.V.U3 ReciprocityTheory.Gal
variable {l : ℕ} [Fact l.Prime]
variable {E : Type} [Field E] [Algebra ℚ_[l] E] [Algebra ℤ_[l] E]
variable {B : Type} [CommRing B] [Algebra E B] [TopologicalSpace B]
omit [TopologicalSpace B]
namespace UpperTheory.V.Loc
theorem _root_.solution [Algebra ℚ_[l] B] [Algebra ℤ_[l] B] [IsScalarTower ℤ_[l] ℚ_[l] B] [IsScalarTower ℤ_[l] ℚ_[l] E]
    [IsScalarTower ℚ_[l] E B] (g : GQ l) : Units.map (algebraMap E B : E →* B) (cycA l l E g) = cycA l l B g := by
  apply Units.ext
  change algebraMap E B (algebraMap ℤ_[l] E _) = algebraMap ℤ_[l] B _
  rw [IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] E, IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] B,
    ← IsScalarTower.algebraMap_apply ℚ_[l] E B]
end UpperTheory.V.Loc

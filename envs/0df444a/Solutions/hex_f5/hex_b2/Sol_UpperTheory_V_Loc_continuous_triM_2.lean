-- Prove2me | solution 2 for UpperTheory.V.Loc.continuous_triM
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:00:48.623885+00:00
-- url     : https://prove2.me/submissions/60b65a48-7969-4611-ae57-70ec1646051e

import Mathlib
import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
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
variable {G B : Type} [Group G] [TopologicalSpace G] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
theorem solution {X : Type} [TopologicalSpace X] {t : X → Fin 3 → Bˣ} {x y z : X → B}
    (ht : ∀ i, Continuous fun g => (t g i : B)) (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    Continuous fun g => triM (t g) (x g) (y g) (z g) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold triM; first | fun_prop | continuity | measurability | simp_all | aesop)

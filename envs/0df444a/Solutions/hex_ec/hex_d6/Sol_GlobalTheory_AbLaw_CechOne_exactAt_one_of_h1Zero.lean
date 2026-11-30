-- Prove2me | solution 1 for GlobalTheory.AbLaw.CechOne.exactAt_one_of_h1Zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T16:33:38.810431+00:00
-- url     : https://prove2.me/submissions/543c5623-175a-48b3-8911-5ea6ebb3f624

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_df.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CechHOneVanishesOnOpenOfIsAffineOpen
import Theorems.hex_60.hex_fe.Thm_GlobalTheory_AbLaw_CechOne_h1Zero_iff
import Theorems.hex_ae.hex_01.Thm_GlobalTheory_AbLaw_CechOne_exactAt_one_of_h1ZeroOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.CechOne
open SecOn
variable {X : Scheme.{0}} {R : Type} [CommRing R]
variable {M : LB X}
variable {κ : Type} [LinearOrder κ] (f : X ⟶ Spec (CommRingCat.of R)) (M) (D : κ → X.Opens)
variable {D}
variable {M}
namespace GlobalTheory.AbLaw.CechOne
theorem _root_.solution (hM : M.IsLB) (hc : ⨆ i, D i = ⊤) (h : FirstCohomologyVanishes M) :
    (cechLB f M D).ExactAt 1 :=
  exactAt_one_of_h1ZeroOn f (fun _ => le_top) hc.ge ((h1Zero_iff hM).1 h)
end GlobalTheory.AbLaw.CechOne

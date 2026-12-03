-- Prove2me | solution 1 for GlobalTheory.AbLaw.d_secTermBaseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:07:54.510628+00:00
-- url     : https://prove2.me/submissions/2746af14-6331-47ee-b64d-1ecedbe44323

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulEqMapOfIsCompactOfIsQuasiSeparated
import Definitions.hex_5f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_BijectiveToPushforwardComp
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Theorems.hex_c4.hex_28.Thm_GlobalTheory_Cube_d_termBaseChange
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.AbLaw
variable {X X' : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
variable {κ : Type} {f : X ⟶ Spec (CommRingCat.of R)} {f' : X' ⟶ Spec (CommRingCat.of R')}
  {π : X' ⟶ X} (M : LB X) (D : κ → X.Opens)
variable [Algebra R R']
namespace GlobalTheory.AbLaw
theorem _root_.solution [LinearOrder κ]
    (w : π ≫ f = f' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) (p : ℕ)
    (x : R' ⊗[R] GlobalTheory.Cube.Term (secCube f M D) p) :
    GlobalTheory.Cube.d _ p (secTermBaseChange M D w p x) =
      secTermBaseChange M D w (p + 1) ((GlobalTheory.Cube.d (secCube f M D) p).baseChange R' x) :=
  (GlobalTheory.Cube.termMap_d (secCubeBaseChange M D w) p _).symm.trans
    (congrArg (GlobalTheory.Cube.termMap (secCubeBaseChange M D w) (p + 1))
      (GlobalTheory.Cube.d_termBaseChange R' (secCube f M D) p x))
end GlobalTheory.AbLaw

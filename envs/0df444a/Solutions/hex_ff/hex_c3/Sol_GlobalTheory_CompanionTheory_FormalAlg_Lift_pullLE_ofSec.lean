-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.pullLE_ofSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:09:33.382387+00:00
-- url     : https://prove2.me/submissions/e915dcc1-d225-45b8-845d-3caadeba435c

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_9f.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningAffinePreimageStatement
import Definitions.hex_33.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningRestrictionCompatibleOpensStatement
import Definitions.hex_d4.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftProjectiveEmbeddingCompatible
import Theorems.hex_6a.hex_3e.Thm_GlobalTheory_AbLaw_SecOn_coord_pullLE
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_ProjSpace_resG_appLE
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
variable {X X' : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
theorem _root_.solution {M : LB X} (π : X' ⟶ X) (V : X.Opens) (V' : X'.Opens) (e : V' ≤ π ⁻¹ᵁ V)
    (s : LB.Sec M) :
    SecOn.pullLE M π V V' e (GlobalTheory.LB.ofSec s V) = GlobalTheory.LB.ofSec (secPull s π) V' := by
  refine GlobalTheory.LB.sec_ext fun j => ?_
  rw [SecOn.coord_pullLE, GlobalTheory.LB.coord_ofSec, GlobalTheory.LB.coord_ofSec, GlobalTheory.LB.appLE_resG]
  change _ = resG X' _ ((π.appLE _ _ (GlobalTheory.LB.pull_U_le π j)).hom (s.f (j PUnit.unit)))
  rw [GlobalTheory.LB.resG_appLE]
end GlobalTheory.CompanionTheory.FormalAlg.Lift

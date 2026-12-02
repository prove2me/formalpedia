-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.EvMkPf.phi_freeGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T16:47:02.408711+00:00
-- url     : https://prove2.me/submissions/6e7f8120-8fe1-4b89-8ebc-e874beb32264

import Definitions.hex_84.hex_95.Def_Development_EtaleCohomology_TateTwists_EtaleSemilinearCohomologyOperationExistsOfEvalua
import Definitions.hex_51.hex_a1.Def_Development_EtaleCohomology_TateTwists_PpEvMkPf
import Theorems.hex_f0.hex_e6.Thm_LateralTheory_EtaleFoundations_EvMkPf_phi_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.EvMkPf
variable {R : Type} [CommRing R] {E : Spc} {I : Cx R}
namespace LateralTheory.EtaleFoundations.EvMkPf
theorem _root_.solution (k : ℕ) (s : ℤ) (F : ∀ U : Scheme.{0}, Sx E k U → Sec (I.X s) U)
    (hF : ∀ (V U : Scheme.{0}) (g : V ⟶ U) (x : Sx E k U), Sec.res g (F U x) = F V (x.res g))
    (U : Scheme.{0}) (x : Sx E k U) :
    ((phi k s F hF).hom.app (op U)).hom (freeGen R _ U x) = F U x := by
  have h2 := congrArg (fun f => (f.app (op U)).hom (ModuleCat.freeMk (R := ULift.{1} R) (ULift.up.{1} x))) (phi_unit k s F hF)
  exact h2.trans (ModuleCat.freeDesc_apply _ _)
end LateralTheory.EtaleFoundations.EvMkPf

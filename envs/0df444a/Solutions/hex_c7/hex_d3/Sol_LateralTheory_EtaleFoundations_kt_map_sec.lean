-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.kt_map_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:51:54.830741+00:00
-- url     : https://prove2.me/submissions/282c2867-5923-4b43-9977-c54fb5467358

import Definitions.hex_97.hex_90.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleMonoMuTwistIntoTorsorSheafOfMuQuotien
import Definitions.hex_9f.hex_75.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleMonoMuTwistIntoTorsorSheafOfMuQuotientAndPreshe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations
namespace LateralTheory.EtaleFoundations
theorem _root_.solution (q : ℕ) (T G : CommRingCat.{0} ⥤ ModuleCat.{1} (ULift.{1} (ZMod q))) (ι : T ⟶ G) (U : Scheme.{0})
    (x : T.obj Γ(U, ⊤)) :
    Sec.map ((presheafToSheaf Scheme.etaleTopology _).map (Functor.whiskerLeft Scheme.Γ ι)) (ofRings.sec T U x) =
      ofRings.sec G U ((ι.app _).hom x) := by
  unfold Sec.map ofRings.sec
  have := congrArg (fun f => (ModuleCat.Hom.hom (NatTrans.app f (op U))) x)
    (toSheafify_naturality Scheme.etaleTopology (Functor.whiskerLeft Scheme.Γ ι))
  exact this.symm
end LateralTheory.EtaleFoundations

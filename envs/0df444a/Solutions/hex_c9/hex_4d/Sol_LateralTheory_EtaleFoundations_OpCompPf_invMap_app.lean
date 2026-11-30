-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.OpCompPf.invMap_app
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:30:09.303679+00:00
-- url     : https://prove2.me/submissions/fdf80c2c-7147-4d0f-b2c9-ab5962971dcc

import Definitions.hex_2c.hex_09.Def_Development_EtaleCohomology_TateTwists_EtaleCochainSemilinearMapCompCompatible
import Definitions.hex_db.hex_b3.Def_Development_EtaleCohomology_TateTwists_EtaleCohomologyOperationCompOfImageSpec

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
open LateralTheory.EtaleFoundations.OpCompPf
namespace LateralTheory.EtaleFoundations.OpCompPf
theorem _root_.solution {S R : Type} [CommRing S] [CommRing R] {I : Cx S} {J : Cx R} (ρ : SemiMap I J)
    (hb : ∀ (U : Scheme.{0}) (s : ℤ), Function.Bijective (ρ.app U s)) (U : Scheme.{0}) (s : ℤ) (a : Sec (J.X s) U) :
    ρ.app U s ((invMap ρ hb).app U s a) = a :=
  (AddEquiv.ofBijective (ρ.app U s) (hb U s)).apply_symm_apply a
end LateralTheory.EtaleFoundations.OpCompPf

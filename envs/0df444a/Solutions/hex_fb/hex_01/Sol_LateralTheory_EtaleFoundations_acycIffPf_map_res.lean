-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.acycIffPf.map_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:31:40.152412+00:00
-- url     : https://prove2.me/submissions/69fb67b2-0f66-4ca2-b177-64ff17ac18d2

import Definitions.hex_20.hex_55.Def_Development_EtaleCohomology_TateTwists_acycPf
import Definitions.hex_34.hex_c7.Def_Development_EtaleCohomology_TateTwists_acycIffPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.acycIffPf
variable {R : Type} [CommRing R]
namespace LateralTheory.EtaleFoundations.acycIffPf
theorem _root_.solution {F G : Shv R} (φ : F ⟶ G) {V U : Scheme.{0}} (g : V ⟶ U) (x : Sec F U) :
    Sec.map φ (Sec.res g x) = Sec.res g (Sec.map φ x) :=
  congrArg (fun f => f.hom x) (φ.hom.naturality g.op)
end LateralTheory.EtaleFoundations.acycIffPf

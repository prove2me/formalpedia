-- Prove2me | solution 1 for LateralTheory.E.FreeSheafGeneratorLifts.hmul_bd_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:27:56.464055+00:00
-- url     : https://prove2.me/submissions/7598c9a9-9fff-4140-ba23-a38d7cd44962

import Definitions.hex_3a.hex_84.Def_Development_EtaleCohomology_EtaleSheaves_LeafHAWBounds
import Definitions.hex_4d.hex_57.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupLeibnizOfPairing
import Definitions.hex_2d.hex_6e.Def_Development_EtaleCohomology_EtaleSheaves_WeightBoundsExistence
import Theorems.hex_08.hex_ae.Thm_LateralTheory_EtaleFoundations_AWLeib_bd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.KummerTheory.AW LateralTheory.EtaleFoundations.AWLeib LateralTheory.E.LeafHtpyAWPf
open LateralTheory LateralTheory.E LateralTheory.E.FreeSheafGeneratorLifts
variable {R : Type} [CommRing R] {I J K : Cx R}
namespace LateralTheory.E.FreeSheafGeneratorLifts
theorem _root_.solution (H : HFam R I J K) {E : Spc} {U : Scheme.{0}} (s t w : ℤ) (h : s + t = w + 1)
    (f : ∀ q : ℕ, Sx E q U → Sec (I.X s) U) (p : ℕ) (y : Sx E p U) (b : Sec (J.X t) U) :
    H U s t w h (bd f p y) b = bd (fun q z => H U s t w h (f q z) b) p y :=
  bd_map (((H U s t w h).flip b).toAddMonoidHom) f p y
end LateralTheory.E.FreeSheafGeneratorLifts

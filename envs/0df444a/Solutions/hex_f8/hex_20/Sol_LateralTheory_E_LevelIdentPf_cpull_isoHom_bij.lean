-- Prove2me | solution 1 for LateralTheory.E.LevelIdentPf.cpull_isoHom_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:09:29.453076+00:00
-- url     : https://prove2.me/submissions/f54c2956-4d55-422a-b4d6-ccb04a4f555b

import Definitions.hex_a7.hex_fb.Def_Development_EtaleCohomology_EtaleSheaves_DescentInduction
import Definitions.hex_df.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LevelIdentPf
import Theorems.hex_26.hex_cc.Thm_LateralTheory_E_LevelIdentPf_cpull_iso_bij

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
open LateralTheory LateralTheory.E LateralTheory.E.LevelIdentPf
variable {R : Type} [CommRing R]
namespace LateralTheory.E.LevelIdentPf
theorem _root_.solution {K L : Cx R} (i : K ≅ L) (I : Cx R) (n : ℤ) : Function.Bijective (cpull i.hom I n) :=
  cpull_iso_bij (HomotopyEquiv.ofIso i) I n
end LateralTheory.E.LevelIdentPf

-- Prove2me | solution 1 for P2M_LateralTheory_E_FreeSheafGeneratorLifts_ev_sub__0db27164595a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:31:42.195816+00:00
-- url     : https://prove2.me/submissions/451e068a-e630-4084-ab25-ef4f6dbc9fc3

import Definitions.hex_3a.hex_84.Def_Development_EtaleCohomology_EtaleSheaves_LeafHAWBounds
import Definitions.hex_4d.hex_57.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupLeibnizOfPairing
import Definitions.hex_2d.hex_6e.Def_Development_EtaleCohomology_EtaleSheaves_WeightBoundsExistence
import Theorems.hex_bc.hex_5f.Thm_LateralTheory_KummerTheory_AW_ev_add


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
namespace LateralTheory.E.FreeSheafGeneratorLifts
theorem _root_.solution {R : Type} [CommRing R] {E : Spc} {I : Cx R} {n : ℤ} (a b : Cochain ((chains R).obj E) I n) (p : ℕ) (s : ℤ)
    (h : -(p : ℤ) + n = s) (U : Scheme.{0}) (x : Sx E p U) : ev (a - b) p s h U x = ev a p s h U x - ev b p s h U x := by
  have := ev_add (a - b) b p s h U x
  rw [sub_add_cancel] at this
  rw [this]; abel
end LateralTheory.E.FreeSheafGeneratorLifts

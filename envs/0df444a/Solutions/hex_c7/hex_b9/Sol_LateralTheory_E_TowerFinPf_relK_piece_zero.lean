-- Prove2me | solution 1 for LateralTheory.E.TowerFinPf.relK_piece_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T16:02:46.594947+00:00
-- url     : https://prove2.me/submissions/2ed88705-2290-4773-bd15-91503eca6987

import Definitions.hex_45.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_FiltPf
import Definitions.hex_7b.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_TowerFinPf
import Theorems.hex_71.hex_64.Thm_LateralTheory_E_TowerFinPf_relY_zero
import Theorems.hex_5f.hex_63.Thm_LateralTheory_E_FiltPf_relK_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Category Pretriangulated GlobalTheory.EtC LateralTheory.E.TruncationPieces LateralTheory.E.FiltPf
open LateralTheory LateralTheory.E LateralTheory.E.TowerFinPf
variable (R : Type) [CommRing R] (F : Shv R) (n : ℤ)
namespace LateralTheory.E.TowerFinPf
theorem _root_.solution {K L : Cx R} (f : K ⟶ L) (p : ℕ) (hK : IsZero (K.X (-(p : ℤ)))) (hL : IsZero (L.X (-(p : ℤ)))) :
    RelK R F n (pieceC R f p) :=
  (relK_iff R _ F n).2 (relY_zero R F n _
    ((Q R).map_isZero ((HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) _).map_isZero hK))
    ((Q R).map_isZero ((HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) _).map_isZero hL)))
end LateralTheory.E.TowerFinPf

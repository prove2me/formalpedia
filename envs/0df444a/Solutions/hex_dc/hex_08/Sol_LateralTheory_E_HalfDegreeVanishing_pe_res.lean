-- Prove2me | solution 1 for LateralTheory.E.HalfDegreeVanishing.pe_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:05:34.606534+00:00
-- url     : https://prove2.me/submissions/0833251c-04bf-4b9c-abf2-9cd05e8e0f34

import Definitions.hex_5a.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_HalfDegreeVanishing_SecondBlockUnimodularLocusInclusionMono
import Definitions.hex_a9.hex_d3.Def_Development_EtaleCohomology_EtaleSheaves_HalfDegreeVanishing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf
open LateralTheory LateralTheory.E LateralTheory.E.HalfDegreeVanishing
variable {E : Spc} {a b : ℕ} (V : E ⟶ ofCat (glCat a)) (W : E ⟶ ofCat (glCat b))
namespace LateralTheory.E.HalfDegreeVanishing
theorem _root_.solution {n : ℕ} {X Y : Scheme.{0}} (k : Y ⟶ X) (x : Sx (PB (bsumOf V W)) n X) :
    pe V W (((PB (bsumOf V W)).obj (op (SimplexCategory.mk n))).map k.op x) = (E.obj (op (SimplexCategory.mk n))).map k.op (pe V W x) :=
  ConcreteCategory.congr_hom (((pullback.fst (bsumOf V W) (PGL.pr (a + b))).app (op (SimplexCategory.mk n))).naturality k.op) x
end LateralTheory.E.HalfDegreeVanishing

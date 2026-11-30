-- Prove2me | solution 1 for LateralTheory.E.ChernCocycleFaceFormulas.lineUnit_face1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:01:44.981084+00:00
-- url     : https://prove2.me/submissions/1908f6a6-8a83-4a11-b81b-8ad6e9665b8e

import Definitions.hex_89.hex_cc.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassEvaluation
import Definitions.hex_31.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassCocycleSecond
import Theorems.hex_19.hex_47.Thm_LateralTheory_E_ChernCocycleFaceFormulas_glMat_face1
import Theorems.hex_a7.hex_e5.Thm_LateralTheory_E_ChernCocycleFaceFormulas_L_map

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
open LateralTheory LateralTheory.E LateralTheory.E.ChernCocycleFaceFormulas
namespace LateralTheory.E.ChernCocycleFaceFormulas
theorem _root_.solution {E : Spc} (L : E ⟶ ofCat (glCat 1)) {U : Scheme.{0}} (x : Sx E 2 U) :
    lineUnit L (x.face 1) = lineUnit L (x.sub 0 1 (by omega)) * lineUnit L (x.sub 1 1 (by omega)) := by
  have key := glMat_face1 ((L.app (op (SimplexCategory.mk 2))).app (op U) x)
  unfold lineUnit
  unfold Sx.face Sx.sub SimplicialObject.δ at *
  rw [L_map, L_map, L_map, key, map_mul, mul_comm]
end LateralTheory.E.ChernCocycleFaceFormulas

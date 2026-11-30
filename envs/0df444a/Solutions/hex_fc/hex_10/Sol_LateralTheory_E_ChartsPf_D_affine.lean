-- Prove2me | solution 1 for LateralTheory.E.ChartsPf.D_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:00:31.549352+00:00
-- url     : https://prove2.me/submissions/a7d848cb-5d08-426b-8ebd-3b08362b5c4f

import Definitions.hex_49.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_LineOneCut
import Definitions.hex_96.hex_98.Def_Development_EtaleCohomology_EtaleSheaves_ChartsPf
import Theorems.hex_7e.hex_f3.Thm_LateralTheory_E_ChartsPf_X_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.ChartsPf
attribute [local instance] MvPolynomial.gradedAlgebra
namespace LateralTheory.E.ChartsPf
theorem _root_.solution (i : Fin 2) : IsAffineOpen (D i) :=
  Proj.isAffineOpen_basicOpen _ _ (X_mem i) one_pos
end LateralTheory.E.ChartsPf

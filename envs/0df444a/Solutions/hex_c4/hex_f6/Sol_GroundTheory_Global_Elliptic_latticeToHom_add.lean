-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.latticeToHom_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:01:01.058244+00:00
-- url     : https://prove2.me/submissions/994d6b11-7d9a-4509-be2c-ea95e33f3643

import Mathlib
import Definitions.hex_a8.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicIsogeny
import Definitions.hex_6e.hex_cb.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenySeparable
import Definitions.hex_13.hex_bb.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicConverse
import Theorems.hex_78.hex_eb.Thm_GroundTheory_Global_Elliptic_homConst_injective
import Theorems.hex_ae.hex_de.Thm_GroundTheory_Global_Elliptic_homConst_latticeToHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian KaehlerDifferential
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {L₁ L₂ : PeriodPair}
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (α β : latticeHom L₁ L₂) :
    latticeToHom (α + β) = latticeToHom α + latticeToHom β :=
  homConst_injective (by
    rw [map_add, homConst_latticeToHom, homConst_latticeToHom, homConst_latticeToHom]
    rfl)
end GroundTheory.Global.Elliptic

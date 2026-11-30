-- Prove2me | solution 1 for P2M_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_map_sub__d8451ca4d13f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:43:45.156482+00:00
-- url     : https://prove2.me/submissions/d861dc56-5cc8-4fb0-aa6f-c2cd32d95c88

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_60.hex_6a.Def_Development_EtaleCohomology_KummerTheory_GluePf
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_90.hex_82.Def_Development_EtaleCohomology_CohomologicalPurity_LeafStepPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.Flq LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
variable {R : Type} [CommRing R]
namespace LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
theorem _root_.solution {F G : Shv R} (φ : F ⟶ G) {A : Scheme.{0}} (x y : Sec F A) :
    Sec.map φ (x - y) = Sec.map φ x - Sec.map φ y := map_sub (φ.hom.app (op A)).hom x y
end LateralTheory.CohomologicalPurity.Cl.Flq.StepPf

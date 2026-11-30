-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.BN_rs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:00:15.671792+00:00
-- url     : https://prove2.me/submissions/1ae1887d-39ff-4e64-8439-6ce18b768e6d

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_60.hex_6a.Def_Development_EtaleCohomology_KummerTheory_GluePf
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_90.hex_82.Def_Development_EtaleCohomology_CohomologicalPurity_LeafStepPf
import Theorems.hex_ee.hex_23.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_BN_of_bd
import Theorems.hex_9a.hex_b0.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_bd_rs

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
theorem _root_.solution {K : Cx R} {X : Scheme.{0}} {U V W : X.Opens} {n : ℤ} (h : V ≤ W) :
    ∀ a ∈ BN K U n W, rs h a ∈ BN K U n V := by
  intro a ha
  have : BN K U n W ≤ (BN K U n V).comap ((K.X n).obj.map (X.homOfLE h).op).hom.toAddMonoidHom :=
    (AddSubgroup.closure_le _).2 fun b hb => BN_of_bd (bd_rs h hb)
  exact this ha
end LateralTheory.CohomologicalPurity.Cl.Flq.StepPf

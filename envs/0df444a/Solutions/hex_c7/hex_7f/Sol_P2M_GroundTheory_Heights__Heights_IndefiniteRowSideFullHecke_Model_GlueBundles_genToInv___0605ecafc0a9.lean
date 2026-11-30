-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueBundles_genToInv___0605ecafc0a9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:37:08.059407+00:00
-- url     : https://prove2.me/submissions/9a81425c-64f1-4399-bfbd-d8f1985ac2f6

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_4d.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_IsIsoPullbackObjUnitToUnit
import Definitions.hex_a8.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_GlueBundlesSecondOfFirst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
variable (X : Scheme.{0}) (S : Finset Nat.Primes)
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
namespace GlueBundles
theorem _root_.solution : GlueBundles.genToInv X S ≫ (invOpen X (primeProd S)).ι = genTo X := by
  have h := morphismRestrict_ι (genTo X) (invOpen X (primeProd S))
  rw [GlueBundles.genToInv, Category.assoc]
  exact (congrArg (inv (genOpen X (primeProd S)).ι ≫ ·) h).trans (IsIso.inv_hom_id_assoc _ _)
end GlueBundles
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model

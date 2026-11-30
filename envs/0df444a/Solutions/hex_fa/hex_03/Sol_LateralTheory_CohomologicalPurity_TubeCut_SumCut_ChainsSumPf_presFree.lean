-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.SumCut.ChainsSumPf.presFree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:44:10.10278+00:00
-- url     : https://prove2.me/submissions/e8a94ef7-0e2f-4336-a550-fc73b0383159

import Definitions.hex_1e.hex_24.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSumPf
import Definitions.hex_b5.hex_2c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChainsSumPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut LateralTheory.CohomologicalPurity.TubeCut.SumCut LateralTheory.CohomologicalPurity.TubeCut.SumCut.ChainsSumPf
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
variable (R : Type) [CommRing R]
namespace LateralTheory.CohomologicalPurity.TubeCut.SumCut.ChainsSumPf
theorem _root_.solution (A : Type) : PreservesColimitsOfShape (Discrete A) (free R) := by
  have h1 : PreservesColimitsOfSize.{0, 0} (ModuleCat.free (ULift.{1} R)) :=
    (ModuleCat.adj (ULift.{1} R)).leftAdjoint_preservesColimits
  have h2 : PreservesColimitsOfSize.{0, 0} (presheafToSheaf Scheme.etaleTopology.{0} (ModuleCat.{1} (ULift.{1} R))) :=
    (sheafificationAdjunction _ _).leftAdjoint_preservesColimits
  unfold free freeP
  infer_instance
end LateralTheory.CohomologicalPurity.TubeCut.SumCut.ChainsSumPf

-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_SymmStatement_of_found_2fd941f7198b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:00:57.053578+00:00
-- url     : https://prove2.me/submissions/86242db1-a659-4bdd-bd6d-9addaa5b63ee

import Mathlib
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_d3.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsFieldIntersectionExample
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_2f.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsSymmRelabel
import Definitions.hex_c0.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_IntNumCompPerm
import Theorems.hex_7e.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_Targets_SymmStatement_of_type_17d48ba2940d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights.NumbersDVR
universe u v w
namespace GroundTheory.Heights₂.Heights.Targets
namespace SymmStatement
theorem _root_.solution (hR : SymmRelabel.Statement.{u, v, w, 0, 0}) {K : Type v}
    [Fintype K] (F : Type u) [Field F] (ι : K → Type w) [∀ k, Fintype (ι k)] :
    SymmStatement F ι := by
  classical
  let e : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  refine hR F K ι (Fin (Fintype.card K)) (fun j => Fin (Fintype.card (ι (e.symm j)))) e
    (fun k => (Fintype.equivFin (ι k)).trans (finCongr ?_)) (SymmStatement.of_type F _)
  exact congrArg (fun x => Fintype.card (ι x)) (e.symm_apply_apply k).symm
end SymmStatement
end GroundTheory.Heights₂.Heights.Targets

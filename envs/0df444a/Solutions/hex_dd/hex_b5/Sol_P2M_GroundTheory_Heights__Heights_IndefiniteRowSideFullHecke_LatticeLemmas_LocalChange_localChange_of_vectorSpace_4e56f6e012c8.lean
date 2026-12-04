-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LatticeLemmas_LocalChange_localChange_of_vectorSpace_4e56f6e012c8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:31:50.035769+00:00
-- url     : https://prove2.me/submissions/2d0f302e-2404-45db-9238-67083e8b42f9

import Mathlib
import Definitions.hex_8c.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_Statements
import Definitions.hex_d9.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLocalChange
import Definitions.hex_ca.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_LatticeOfLocalisationsHyps
import Definitions.hex_12.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_LocalChangeOfVectorSpace
import Theorems.hex_b6.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LatticeLemmas_LocalChangeEq_bAt_of_aAt_bd1074445082

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LatticeLemmas
open NumberField NumberField.ComplexEmbedding TensorProduct IsDedekindDomain
  GroundTheory.Heights₂.Heights.ComplexAt
universe u v
noncomputable section
set_option linter.unusedSectionVars false
open LocalChangeEq
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LatticeLemmas
namespace LocalChange
private theorem p2mGenuineProof (hA : GroundTheory.Heights₂.Heights.LatticeLemmas.LocalChange.Statement.{u, max u v}) :
    LocalChange.Statement.{u} := by
  intro K _ _ r
  exact bAt_of_aAt (V := ULift.{v} (Fin r → K)) ULift.moduleEquiv (hA K (ULift.{v} (Fin r → K)))
def p2mSubmittedType : Prop := GroundTheory.Heights₂.Heights.LatticeLemmas.LocalChange.Statement.{u, max u v} → LocalChange.Statement.{u}

theorem _root_.solution : p2mSubmittedType.{u,v} := @p2mGenuineProof.{u,v}

end LocalChange
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LatticeLemmas

-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_PrimesLogSum_proof_4d26630b9f8b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:41:59.42817+00:00
-- url     : https://prove2.me/submissions/4332157b-b7f2-4884-83e3-3117d8ec16be

import Mathlib
import Definitions.hex_b9.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PPrimeLogSum
import Definitions.hex_f8.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_ImportsBis
import Definitions.hex_71.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PPrimesLogSum
import Theorems.hex_de.hex_42.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_PrimesLogSum_equiv_1c8b156c245c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open GroundTheory.Heights₂.Heights.TheoremB.PrimesLogSum
namespace GroundTheory.Heights₂.Heights.TheoremB.PrimesLogSum
theorem _root_.solution (h : NineStatements.PrimeLogSum.Statement) : IndefiniteRowSideFullHecke.TheoremB.PrimesLogSum.Statement :=
  IndefiniteRowSideFullHecke.TheoremB.PrimesLogSum.equiv.mp h
end GroundTheory.Heights₂.Heights.TheoremB.PrimesLogSum

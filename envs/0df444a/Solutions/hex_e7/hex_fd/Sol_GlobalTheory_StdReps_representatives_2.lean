-- Prove2me | solution 2 for GlobalTheory.StdReps.representatives
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:12.778979+00:00
-- url     : https://prove2.me/submissions/da58aa6a-ee14-4e6c-9451-031809354a6d

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
import Definitions.hex_d6.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardDeterminantUnit
import Definitions.hex_5f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryCarries
import Theorems.hex_11.hex_e0.Thm_GlobalTheory_StdReps_representativesSplit
import Theorems.hex_90.hex_bd.Thm_GlobalTheory_IndefiniteRowSideFullHecke_StandardDeterminantUnit_representatives_of_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.StdReps
open Formalism.L2.Col Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [StarRing E]
namespace GlobalTheory.StdReps
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.StandardDeterminantUnit.Representatives :=
  GlobalTheory.IndefiniteRowSideFullHecke.StandardDeterminantUnit.representatives_of_split representativesSplit
end GlobalTheory.StdReps

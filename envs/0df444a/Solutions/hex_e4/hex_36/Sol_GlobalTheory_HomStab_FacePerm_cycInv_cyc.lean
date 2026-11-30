-- Prove2me | solution 1 for GlobalTheory.HomStab.FacePerm.cycInv_cyc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:01:23.858745+00:00
-- url     : https://prove2.me/submissions/25a32da1-6f2a-46a9-a9d7-ce2d7d2afb92

import Mathlib
import Definitions.hex_7b.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_MemSplitSeqIff
import Definitions.hex_75.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KAcyclicHomology
import Definitions.hex_a2.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_FaceStdSeqGLConjugateCommutingStab
import Theorems.hex_9e.hex_0d.Thm_GlobalTheory_HomStab_FacePerm_cyc_val
import Theorems.hex_39.hex_86.Thm_GlobalTheory_HomStab_FacePerm_cycInv_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab GlobalTheory.SeqCx UpperTheory.V.KL
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.HomStab GlobalTheory.HomStab.FacePerm
variable (R : Type) [CommRing R] {n : ℕ}
variable (m i : ℕ) (hmi : m + i < n)
namespace GlobalTheory.HomStab.FacePerm
theorem _root_.solution (k : Fin n) : cycInv m i hmi (cyc m i hmi k) = k := by
  apply Fin.ext
  rw [cycInv_val, cyc_val]
  split_ifs <;> omega
end GlobalTheory.HomStab.FacePerm

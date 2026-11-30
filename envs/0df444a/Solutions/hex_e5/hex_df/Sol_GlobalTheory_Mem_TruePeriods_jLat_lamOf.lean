-- Prove2me | solution 1 for GlobalTheory.Mem.TruePeriods.jLat_lamOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:29:13.329594+00:00
-- url     : https://prove2.me/submissions/90f9cc0e-f165-4d21-9c57-cecdee2240c7

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Retie
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EisGEqZeroOfInfinite
import Definitions.hex_ac.hex_72.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsPowPrincipalFractionalIdeal
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLattice
import Definitions.hex_46.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemInvMulDifferent
import Definitions.hex_7b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPeriodPairBaseLat
import Definitions.hex_7a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeanSquareEvenThetaTwelfthRootInvariant
import Theorems.hex_b3.hex_28.Thm_GlobalTheory_Mem_TruePeriods_lamOf_eq_map
import Theorems.hex_3f.hex_77.Thm_GlobalTheory_Mem_TruePeriods_delta_ne_zero
import Theorems.hex_3e.hex_5c.Thm_GlobalTheory_Mem_Per_Model_jLat_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.Mem.Per GlobalTheory.Glob
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TruePeriods
variable {D : D7} {δ : ℂ} {M : IntermediateField ℚ ℂ}
namespace GlobalTheory.Mem.TruePeriods
theorem _root_.solution (h : IsDiscriminantTwelfthRootOfIdealLattice D D.host.ccK δ) : jLat (lamOf D D.host.ccK δ) = jLat (baseLat D.host) := by
  rw [lamOf_eq_map, Model.jLat_map _ _ (delta_ne_zero h)]
end GlobalTheory.Mem.TruePeriods

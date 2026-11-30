-- Prove2me | solution 1 for GlobalTheory.Mem.TruePeriods.discr_baseLat_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:14:04.416069+00:00
-- url     : https://prove2.me/submissions/bab4908f-a9f1-44c0-a1fa-a71397f7cbc1

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Retie
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EisGEqZeroOfInfinite
import Definitions.hex_ac.hex_72.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsPowPrincipalFractionalIdeal
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLattice
import Definitions.hex_46.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemInvMulDifferent
import Definitions.hex_7b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPeriodPairBaseLat
import Definitions.hex_7a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeanSquareEvenThetaTwelfthRootInvariant
import Theorems.hex_71.hex_9a.Thm_GlobalTheory_LatticeInvariants_invariants_dictionary
import Theorems.hex_64.hex_fd.Thm_GlobalTheory_Mem_Per_ConjCM_exists_periodPair_baseLat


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
theorem _root_.solution (D : D7) : TaylorLogMetric.discr (baseLat D.host) ≠ 0 := by
  obtain ⟨L, hL⟩ := GlobalTheory.Mem.Per.ConjCM.exists_periodPair_baseLat D.host
  exact (GlobalTheory.LatticeInvariants.invariants_dictionary L _ hL).2.2.1
end GlobalTheory.Mem.TruePeriods

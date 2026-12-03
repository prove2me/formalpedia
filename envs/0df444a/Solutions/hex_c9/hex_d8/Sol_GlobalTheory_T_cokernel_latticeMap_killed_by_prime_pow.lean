-- Prove2me | solution 1 for GlobalTheory.T.cokernel_latticeMap_killed_by_prime_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:33:52.461264+00:00
-- url     : https://prove2.me/submissions/b6fd184a-9b89-4f1e-8917-ead439c8df69

import Mathlib
import Definitions.hex_b3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CokernelLatticeMapKilledByPrimePow
import Definitions.hex_8c.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RepresentationBounds
import Definitions.hex_53.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CokernelLatticeMapKilledByPrimePowStatement
import Theorems.hex_36.hex_1c.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_main
import Theorems.hex_4a.hex_c5.Thm_Formalism_LIFT_CocyclePolynomialSubmodules_main
import Theorems.hex_e3.hex_3d.Thm_GlobalTheory_DegreeRaise_main
import Theorems.hex_65.hex_c5.Thm_GlobalTheory_InertiaEigenvalues_PowerSeriesFree_main
import Theorems.hex_06.hex_7c.Thm_GlobalTheory_PowKill_main
import Theorems.hex_31.hex_eb.Thm_GlobalTheory_Proof_cokernel_latticeMap_killed_by_prime_pow_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.RepresentationBounds.Stmt := by
  first | exact @GlobalTheory.Proof.cokernel_latticeMap_killed_by_prime_pow.main | exact GlobalTheory.Proof.cokernel_latticeMap_killed_by_prime_pow.main | (intros; apply GlobalTheory.Proof.cokernel_latticeMap_killed_by_prime_pow.main <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for GlobalTheory.MomOne.UW.ell_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:09:50.759248+00:00
-- url     : https://prove2.me/submissions/3ecf603d-8d72-482b-93ad-6cdb249a0493

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_76.hex_25.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_WeierstrassPAddOfNeOfDerivNeZero
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_MomOne_UW_meromorphic_y
import Theorems.hex_3a.hex_67.Thm_GlobalTheory_MomOne_UW_y_add
import Theorems.hex_0b.hex_2e.Thm_GlobalTheory_eventually_ne_notMem_periodLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne Filter PeriodPair
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.UW
variable {q : ℕ} [Fact q.Prime] (M : Mdl q)
namespace GlobalTheory.MomOne.UW
theorem _root_.solution : Ell M.L M.w := by
  refine ⟨fun z₀ => ?_, fun l hl z => ?_⟩
  · have hm : MeromorphicAt (fun t => -1 / M.y t) z₀ := by
      have := meromorphic_y M z₀
      fun_prop
    refine hm.congr ?_
    filter_upwards [GlobalTheory.eventually_ne_notMem_periodLattice M.L z₀] with t ht
    simp [Mdl.w, ht]
  · have hmem : z + l ∈ M.L.lattice ↔ z ∈ M.L.lattice := add_mem_cancel_right hl
    by_cases hz : z ∈ M.L.lattice
    · have hz' := hmem.mpr hz
      simp [Mdl.w, hz, hz']
    · have hz' : z + l ∉ M.L.lattice := fun h' => hz (hmem.mp h')
      simp [Mdl.w, hz, hz', y_add M hl]
end GlobalTheory.MomOne.UW

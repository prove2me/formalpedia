-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.Onto.Topo.isOpen_nearSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:53:09.176239+00:00
-- url     : https://prove2.me/submissions/51c2a707-3188-467a-ab0b-2d55014d2c84

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_6f.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulMemBall
import Definitions.hex_cf.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenFixedOfSubgroup
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_65.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupOpenCompact
import Theorems.hex_f2.hex_62.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Onto_Topo_isOpen_ballMat
import Theorems.hex_69.hex_8f.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Onto_Topo_nearSet_eq
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Onto GlobalTheory.CompanionTheory.BZPhiPG.Onto.Topo
open GlobalTheory.SplitWeil Topology
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZPhiPG.Onto.Topo
theorem _root_.solution (s : kˣ) (m : ℕ) : IsOpen (nearSet (k := k) s m) := by
  rw [nearSet_eq]
  exact (isOpen_ballMat s m).preimage (Homeomorph.continuous _)
end GlobalTheory.CompanionTheory.BZPhiPG.Onto.Topo

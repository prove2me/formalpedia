-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.Onto.Topo.isCompact_ballMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:54:49.65614+00:00
-- url     : https://prove2.me/submissions/faa7e319-8758-4814-8c38-5f95eafaafc4

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_6f.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulMemBall
import Definitions.hex_cf.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenFixedOfSubgroup
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_65.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupOpenCompact
import Theorems.hex_b4.hex_ec.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Onto_Topo_ballMat_eq
import Theorems.hex_3e.hex_e6.Thm_GlobalTheory_SplitWeil_isCompact_cball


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
theorem _root_.solution (s : kˣ) (m : ℕ) : IsCompact (ballMat (k := k) s m) := by
  have h : IsCompact (Set.pi Set.univ fun _ : Fin m => Set.pi Set.univ fun _ : Fin m => cball s :
      Set (Fin m → Fin m → k)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_cball s
  rw [ballMat_eq]; exact h
end GlobalTheory.CompanionTheory.BZPhiPG.Onto.Topo

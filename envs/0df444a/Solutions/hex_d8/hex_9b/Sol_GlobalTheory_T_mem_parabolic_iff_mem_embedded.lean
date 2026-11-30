-- Prove2me | solution 1 for GlobalTheory.T.mem_parabolic_iff_mem_embedded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:07:49.264307+00:00
-- url     : https://prove2.me/submissions/cfc45e55-6dc5-43e3-b030-91cac9075a4a

import Mathlib
import Definitions.hex_ef.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemParabolicIffMemEmbedded
import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_5e.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemParabolicIffMemEmbeddedStatement
import Theorems.hex_ff.hex_aa.Thm_GlobalTheory_CompanionTheory_LeibPhi_mem_mirabolicParabolic_iff_iotaM_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibPhi Topology
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (m j : ℕ) (y : Mir k (m + j)), y ∈ MirabolicParabolic k m j ↔ embedding₂ k (m + j) y ∈ MirabolicParabolic k m (j + 1) := by
  first | exact @GlobalTheory.CompanionTheory.LeibPhi.mem_mirabolicParabolic_iff_iotaM_mem | exact GlobalTheory.CompanionTheory.LeibPhi.mem_mirabolicParabolic_iff_iotaM_mem | (intros; apply GlobalTheory.CompanionTheory.LeibPhi.mem_mirabolicParabolic_iff_iotaM_mem <;> assumption)
end _root_.GlobalTheory.T

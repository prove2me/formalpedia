-- Prove2me | solution 1 for GlobalTheory.T.parabolic_proj_embedding_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:29:13.679415+00:00
-- url     : https://prove2.me/submissions/8aa95e54-0bb6-434e-93a9-4ab5ce56c6d6

import Mathlib
import Definitions.hex_55.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicProjEmbeddingCompat
import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_b7.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicProjEmbeddingCompatStatement
import Theorems.hex_c3.hex_44.Thm_GlobalTheory_CompanionTheory_LeibPhi_IotaProj_gpProj_iotaM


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
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (m j : ℕ) (y : MirabolicParabolic k m j) (hh : embedding₂ k (m + j) y ∈ MirabolicParabolic k m (j + 1)),
    gpProj k m (j + 1) ⟨_, hh⟩ = ((gpProj k m j y).1, embedding₂ k j (gpProj k m j y).2) := by
  first | exact @GlobalTheory.CompanionTheory.LeibPhi.IotaProj.gpProj_iotaM | exact GlobalTheory.CompanionTheory.LeibPhi.IotaProj.gpProj_iotaM | (intros; apply GlobalTheory.CompanionTheory.LeibPhi.IotaProj.gpProj_iotaM <;> assumption)
end _root_.GlobalTheory.T

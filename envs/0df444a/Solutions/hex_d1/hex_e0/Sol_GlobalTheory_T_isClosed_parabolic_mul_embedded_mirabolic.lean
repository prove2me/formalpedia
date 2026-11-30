-- Prove2me | solution 1 for GlobalTheory.T.isClosed_parabolic_mul_embedded_mirabolic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:16:23.620283+00:00
-- url     : https://prove2.me/submissions/8c643731-52bd-4066-a71e-bac86b2e3c6c

import Mathlib
import Definitions.hex_e1.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClosedParabolicMulEmbeddedMirabolic
import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_d4.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClosedParabolicMulEmbeddedMirabolicStatement
import Theorems.hex_73.hex_61.Thm_GlobalTheory_CompanionTheory_LeibPhi_Closed_isClosed_HGP_iota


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
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (m j : ℕ),
    IsClosed {g : Mir k (m + (j + 1)) | ∃ h ∈ MirabolicParabolic k m (j + 1), ∃ x : Mir k (m + j), g = h * embedding₂ k (m + j) x} := by
  first | exact @GlobalTheory.CompanionTheory.LeibPhi.Closed.isClosed_HGP_iota | exact GlobalTheory.CompanionTheory.LeibPhi.Closed.isClosed_HGP_iota | (intros; apply GlobalTheory.CompanionTheory.LeibPhi.Closed.isClosed_HGP_iota <;> assumption)
end _root_.GlobalTheory.T

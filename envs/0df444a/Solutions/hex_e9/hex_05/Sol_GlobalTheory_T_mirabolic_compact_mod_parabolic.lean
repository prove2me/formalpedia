-- Prove2me | solution 1 for GlobalTheory.T.mirabolic_compact_mod_parabolic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:30:59.164827+00:00
-- url     : https://prove2.me/submissions/b50bc076-b93a-4764-9af3-085c195c21d6

import Mathlib
import Definitions.hex_86.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCompactModParabolic
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_9e.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCompactModParabolicStatement
import Theorems.hex_fb.hex_4b.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Coc_hgp_cocompact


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (i t : ℕ), ∃ C : Set (Mir k ((i + 1) + t)), IsCompact C ∧ ∀ g : Mir k ((i + 1) + t), ∃ h ∈ MirabolicParabolic k (i + 1) t, ∃ c ∈ C, g = h * c := by
  first | exact @GlobalTheory.CompanionTheory.BZPhiPG.Coc.hgp_cocompact | exact GlobalTheory.CompanionTheory.BZPhiPG.Coc.hgp_cocompact | (intros; apply GlobalTheory.CompanionTheory.BZPhiPG.Coc.hgp_cocompact <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZNuPair.DerComap.unipRad_le_derUnip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:23:22.632448+00:00
-- url     : https://prove2.me/submissions/f22443a6-bce7-4e32-b619-0c4a505a1fe6

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_1e.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhitKerLeComapMap
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StdMaxParabolicRadicalLeBlockUnipotentRadical
import Definitions.hex_e2.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerKernelPullbackJacquet
import Theorems.hex_1a.hex_30.Thm_GlobalTheory_CompanionTheory_BZNuPair_DerComap_mem_unipRad_iff
import Theorems.hex_5a.hex_86.Thm_GlobalTheory_CompanionTheory_BZNuPair_DerComap_mem_derUnip_of_col
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.CompanionTheory.BZNuPair
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZNuPair GlobalTheory.CompanionTheory.BZNuPair.DerComap
variable {k : Type} [Field k] {N : ℕ} (d : Fin 2 → ℕ) (h : ∑ a, d a = N)
namespace GlobalTheory.CompanionTheory.BZNuPair.DerComap
theorem _root_.solution : unipRad k (stdBlocks d h) ≤ derUnip k N (d 0) := by
  intro g hg
  have hE := (mem_unipRad_iff d h).1 hg
  refine mem_derUnip_of_col ((mem_unipB k).2 ⟨fun i j hji => ?_, fun i => ?_⟩) fun r i hi => ?_
  · have := Fin.lt_def.1 hji
    rw [hE i j (by omega), one_apply_ne (ne_of_gt hji)]
  · rw [hE i i (by omega), one_apply_eq]
  · exact hE r i (by omega)
end GlobalTheory.CompanionTheory.BZNuPair.DerComap

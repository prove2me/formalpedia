-- Prove2me | solution 1 for GlobalTheory.T.continuous_levi_unipotent_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:20:38.829664+00:00
-- url     : https://prove2.me/submissions/b036f525-5171-4a10-af7d-29ff965ab73a

import Mathlib
import Definitions.hex_e7.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousLeviUnipotentProj
import Mathlib
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUMOfMem
import Definitions.hex_cc.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousLeviUnipotentProjStatement
import Theorems.hex_92.hex_3d.Thm_GlobalTheory_CompanionTheory_BZPsiPG_continuous_levi_uM_mirProj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.BZPsiPG
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ), Continuous (levi k n) ∧ Continuous (uM k n) ∧ Continuous (mirabolicProjection k n) := by
  first | exact @GlobalTheory.CompanionTheory.BZPsiPG.continuous_levi_uM_mirProj | exact GlobalTheory.CompanionTheory.BZPsiPG.continuous_levi_uM_mirProj | (intros; apply GlobalTheory.CompanionTheory.BZPsiPG.continuous_levi_uM_mirProj <;> assumption)
end _root_.GlobalTheory.T

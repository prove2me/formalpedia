-- Prove2me | solution 1 for GlobalTheory.T.mirabolic_restriction_unipotent_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:29:07.790148+00:00
-- url     : https://prove2.me/submissions/eeadc9e4-318a-4256-a719-f4fe526dd624

import Mathlib
import Definitions.hex_80.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicRestrictionUnipotentSmooth
import Mathlib
import Definitions.hex_53.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipMir
import Definitions.hex_b2.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicRestrictionUnipotentSmoothStatement
import Theorems.hex_07.hex_b5.Thm_GlobalTheory_CompanionTheory_MirFourier_isSmooth_comp_unipMir
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.BZMir GroundTheory.LocalField Matrix GlobalTheory.CompanionTheory.MirFourier
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (Mir k n) V), IsSmooth τ → IsSmooth (τ.comp (unipMir k n)) := by
  first | exact @GlobalTheory.CompanionTheory.MirFourier.isSmooth_comp_unipMir | exact GlobalTheory.CompanionTheory.MirFourier.isSmooth_comp_unipMir | (intros; apply GlobalTheory.CompanionTheory.MirFourier.isSmooth_comp_unipMir <;> assumption)
end _root_.GlobalTheory.T

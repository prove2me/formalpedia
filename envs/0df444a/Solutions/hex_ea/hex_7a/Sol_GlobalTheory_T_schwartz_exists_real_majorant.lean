-- Prove2me | solution 1 for GlobalTheory.T.schwartz_exists_real_majorant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:39.846902+00:00
-- url     : https://prove2.me/submissions/8ec91bc7-fe4e-4f77-85b7-451f2b78502b

import Mathlib
import Definitions.hex_7b.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzExistsRealMajorant
import Mathlib
import Definitions.hex_41.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzExistsRealMajorantStatement
import Theorems.hex_d6.hex_91.Thm_GlobalTheory_CompanionTheory_SchwartzMaj_exists_nonneg_schwartz_majorant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : SchwartzMap E ℂ), ∃ F : SchwartzMap E ℂ, ∀ x, (F x).im = 0 ∧ ‖f x‖ ≤ (F x).re := by
  first | exact @GlobalTheory.CompanionTheory.SchwartzMaj.exists_nonneg_schwartz_majorant | exact GlobalTheory.CompanionTheory.SchwartzMaj.exists_nonneg_schwartz_majorant | (intros; apply GlobalTheory.CompanionTheory.SchwartzMaj.exists_nonneg_schwartz_majorant <;> assumption)
end _root_.GlobalTheory.T

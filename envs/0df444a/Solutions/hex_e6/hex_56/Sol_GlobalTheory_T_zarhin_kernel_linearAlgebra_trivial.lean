-- Prove2me | solution 1 for GlobalTheory.T.zarhin_kernel_linearAlgebra_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:50:40.08171+00:00
-- url     : https://prove2.me/submissions/6320a337-c75f-46da-861c-950b331cca81

import Mathlib
import Definitions.hex_f0.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinKernelLinearAlgebraTrivial
import Definitions.hex_e6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZphiPowPr
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinKernelLinearAlgebraTrivialStatement
import Theorems.hex_0d.hex_e5.Thm_GlobalTheory_ZarhinFam_zarhin_kernel_trivial
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (d : ℕ) (GA GB : Type) [CommGroup GA] [CommGroup GB] (f : GA →* GB) (g : GB →* GA), 0 < d → (∀ a, g (f a) = a ^ d) → ∀ (u : Fin 4 → GA) (v : Fin 4 → GB), (∀ i, f (u i) * ∏ j, v j ^ GlobalTheory.ZarhinFam.quat d j i = 1) → (∀ j, f (∏ i, u i ^ GlobalTheory.ZarhinFam.quat d j i) * v j ^ d = 1) → ((∀ j, v j = 1) → ∀ j, ∏ i, u i ^ GlobalTheory.ZarhinFam.quat d j i = 1) → (∀ i, u i = 1) ∧ ∀ j, v j = 1 := by
  first | (exact @GlobalTheory.ZarhinFam.zarhin_kernel_trivial) | (exact GlobalTheory.ZarhinFam.zarhin_kernel_trivial) | (intros; apply GlobalTheory.ZarhinFam.zarhin_kernel_trivial  <;> assumption)
end _root_.GlobalTheory.T

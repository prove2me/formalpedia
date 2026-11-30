-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.dv_W_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:47:08.134222+00:00
-- url     : https://prove2.me/submissions/9a51b863-e600-46de-a17e-ddd0275041ad

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
import Theorems.hex_0d.hex_2f.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_mem_letters
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r)
variable {F} {L₁ N₁ : ℕ}
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (hV : F.Valid L₁ N₁) (hr : 1 ≤ r) (j y : ℤ) (hy : y ∈ F.letters j) (hW : y ≤ F.fr (j - 1) (r - 1)) :
    ∃ l < r, y = F.fr (j - 1) l := by
  rw [dv_mem_letters] at hy
  have key : ∀ i, i < r → y ≤ F.fr (j - 1) i → ∃ l < r, y = F.fr (j - 1) l := by
    intro i
    induction i with
    | zero => intro h0 h1; exact ⟨0, h0, by omega⟩
    | succ i ih =>
      intro h0 h1
      by_cases h2 : y ≤ F.fr (j - 1) i
      · exact ih (by omega) h2
      · by_cases h3 : y = F.fr (j - 1) (i + 1)
        · exact ⟨i + 1, h0, h3⟩
        · exact absurd hy.2 (hV.2.2.2.2.2.1 (j - 1) i y h0 (by omega) (by omega))
  exact key (r - 1) (by omega) hW
end Formalism.MainNotions.G.symbolGeneratorData

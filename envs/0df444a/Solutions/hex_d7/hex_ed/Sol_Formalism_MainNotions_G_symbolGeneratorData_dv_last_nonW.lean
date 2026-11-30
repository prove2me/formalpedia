-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.dv_last_nonW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:52:08.988257+00:00
-- url     : https://prove2.me/submissions/2a3f8910-d487-495c-9e8a-6483740c41f8

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
import Theorems.hex_0d.hex_2f.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_mem_letters
import Theorems.hex_ad.hex_10.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_mem_nonW
import Theorems.hex_8a.hex_4a.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_frame_lt
import Theorems.hex_b2.hex_0a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frame_row_monotone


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
theorem _root_.solution (hV : F.Valid L₁ N₁) (hr : 1 ≤ r) (j : ℤ) : F.fr j (r - 1) ∈ nonW F j := by
  rw [dv_mem_nonW, dv_mem_letters]
  have h1 := frame_row_monotone F L₁ N₁ hV (j - 1) (r - 1) (by omega)
  have h3 := dv_frame_lt hV j
  have h4 := frame_row_monotone F L₁ N₁ hV j (r - 1) (by omega)
  exact ⟨⟨⟨by omega, le_rfl⟩, (hV.2.2.2.2.1 j (r - 1) (by omega)).1⟩, by omega⟩
end Formalism.MainNotions.G.symbolGeneratorData

-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.first_letter_is_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:48:27.55094+00:00
-- url     : https://prove2.me/submissions/bc5f30c3-b1dd-4a63-8ce8-b86e6167b74e

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_c0.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_CoeUntopDLeAlt
import Theorems.hex_5f.hex_f0.Thm_Formalism_MainNotions_G_symbolGeneratorData_letter_enum_mono
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_02.hex_42.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frame_first_entry_le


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
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) {L₁ N₁ : ℕ}
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (hV : F.Valid L₁ N₁) (hr : 1 ≤ r) (j : ℤ) (i : Fin (Mj F j)) (hi : i.val = 0) :
    F.IsW j (eL F j i) := by
  have h1 := frame_first_entry_le hV (j - 1) (r - 1) (by omega)
  have h2 := hV.2.2.2.1 (j - 1)
  have h3 := frame_first_entry_le hV j (r - 1) (by omega)
  rw [sub_add_cancel] at h2
  have hmem : F.fr (j - 1) 0 ∈ F.letters j :=
    Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, (hV.2.2.2.2.1 (j - 1) 0 (by omega)).1⟩
  have hr' : F.fr (j - 1) 0 ∈ Set.range ((F.letters j).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hmem
  obtain ⟨i0, hi0⟩ := hr'
  have h4 : eL F j i ≤ eL F j i0 := letter_enum_mono F j (by rw [Fin.le_def]; omega)
  have h5 : eL F j i0 = F.fr (j - 1) 0 := hi0
  unfold Frames.IsW
  omega
end Formalism.MainNotions.G.symbolGeneratorData

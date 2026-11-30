-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.VolumePerpendicular.IsVol.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:13:28.781834+00:00
-- url     : https://prove2.me/submissions/eab4ca5c-c948-4351-bb1f-4867de2b96a5

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_5a.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_VolumePerpendicular
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.VolumePerpendicular
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
namespace GlobalTheory.IndefiniteRowSideFullHecke.VolumePerpendicular
namespace IsVol
theorem _root_.solution (D : D7) : letI := D.host.cmStar;
    ∀ (W : HSpace D.host.E) (P Q : ℕ) (V V' : ℝ), IsVol D W P Q V → IsVol D W P Q V' → V = V' := by
  intro W P Q V V' h h'
  obtain ⟨hV, ⟨μ, hμ⟩, hall⟩ := h
  obtain ⟨hV', -, hall'⟩ := h'
  obtain ⟨⟨𝓕, h𝓕⟩, h1⟩ := hall μ hμ
  have h2 := (hall' μ hμ).2 𝓕 h𝓕
  exact (ENNReal.ofReal_eq_ofReal_iff hV.le hV'.le).1 ((h1 𝓕 h𝓕).symm.trans h2)
end IsVol
end GlobalTheory.IndefiniteRowSideFullHecke.VolumePerpendicular

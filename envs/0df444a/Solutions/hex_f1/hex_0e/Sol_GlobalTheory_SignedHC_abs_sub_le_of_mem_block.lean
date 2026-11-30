-- Prove2me | solution 1 for GlobalTheory.SignedHC.abs_sub_le_of_mem_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:14:26.09942+00:00
-- url     : https://prove2.me/submissions/9203b18a-8bd2-4d25-870e-6195f0c5687a

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Theorems.hex_e3.hex_f2.Thm_GlobalTheory_SignedHC_mem_block

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC
namespace GlobalTheory.SignedHC
theorem _root_.solution {c x : ℚ} {t : ℕ} (h : x ∈ TPar.block c t) : |x - c| ≤ ((t : ℚ) - 1) / 2 := by
  obtain ⟨a, ha, rfl⟩ := mem_block.1 h
  have h1 : (a : ℚ) + 1 ≤ t := by exact_mod_cast ha
  have h0 : (0 : ℚ) ≤ a := by positivity
  rw [abs_le]; constructor <;> linarith
end GlobalTheory.SignedHC

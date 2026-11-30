-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.lA_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:07:54.108412+00:00
-- url     : https://prove2.me/submissions/eeed89ff-c6dd-4890-ac76-947409b2fa70

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_2a.hex_09.Thm_Formalism_MainNotions_TwistedPlaces_m_ge_one
import Theorems.hex_a7.hex_d6.Thm_Formalism_MainNotions_TwistedPlaces_m_le_k
import Theorems.hex_d8.hex_2a.Thm_Formalism_MainNotions_TwistedPlaces_L_ge_one
import Theorems.hex_45.hex_34.Thm_Formalism_MainNotions_TwistedPlaces_lA_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution : large₂ L ≤ lA L := by
  have hLg := L_ge_one L
  have hd := L.thickDensity_pos
  have hd1 := L.thickDensity_le_one
  have hm : (1 : ℝ) ≤ D.R.m := m_ge_one D
  have hmk : (D.R.m : ℝ) ≤ D.R.k := m_le_k D
  have h1 : (D.R.m : ℝ) * L.de2 ≤ D.R.k := by nlinarith
  rw [lA_eq, le_div_iff₀ (mul_pos (by linarith) hd)]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ large₂ L)]
end Formalism.MainNotions.TwistedPlaces

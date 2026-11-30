-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.stmtF_of_stmtU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:06:26.957739+00:00
-- url     : https://prove2.me/submissions/edd9bc7a-a3ce-4278-90a8-82be56537083

import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistedPlaces
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_39.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ExportFamilies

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
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution {eps : ℝ} (h : UniformExportStatement eps) (Fm : FamP eps) : KudlaFamilyStatement Fm := by
  rintro ⟨Ca, hA⟩
  obtain ⟨C, hC⟩ := h Ca
  obtain ⟨x0, h0⟩ := hC Fm hA
  exact ⟨C, x0, h0⟩
end Formalism.MainNotions.TwistedPlaces

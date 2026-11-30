-- Prove2me | solution 1 for Formalism.L2.SG.Pf.m_plus_independent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:55:59.347524+00:00
-- url     : https://prove2.me/submissions/17dcf783-5576-4018-b7c7-62364bca64fb

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_fb.hex_c4.Thm_Formalism_L2_SG_Pf_Mplus_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.L2.SG.Pf
theorem _root_.solution (g : ℕ) (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) (F' : LFlag S r T') :
    MplusIndep Λ F g F' := by
  intro hL hF P hg ξ₁ ξ₂ h₁ h₂
  exact le_antisymm (Mplus_le g Λ F F' hL hF P hg ξ₁ ξ₂ h₁ h₂) (Mplus_le g Λ F F' hL hF P hg ξ₂ ξ₁ h₂ h₁)
end Formalism.L2.SG.Pf
